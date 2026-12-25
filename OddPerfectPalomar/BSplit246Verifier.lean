module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core
public import OddPerfectPalomar.BSplit246Core

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24
open OddPerfect.Paper.BSplit246
open OddPerfect.Paper.BSplit246.OPN246

namespace OddPerfect.Paper.BSplit246Verifier

/-- Assigned role of a prime in the `{2, 4, 6}` branch-and-bound search state. -/
inductive Role246 where
  | none | r2 | r4 | r6 | rQ1 | rQ5 | rQ
  deriving DecidableEq

def Role246.isQ : Role246 → Bool
  | .rQ1 | .rQ5 | .rQ => true
  | _ => false

def Role246.isReg : Role246 → Bool
  | .r2 | .r4 | .r6 => true
  | _ => false

/-- Verified entry for a single regular row `(p, a)` (`a ∈ {2, 4, 6}`). -/
structure RowEntry246 where
  isPure : Bool
  pf : List (ℕ × ℕ)
  wit : ℕ

/-- Abstract arithmetic lookup table supplied by `BSplit246Cert.lean`. -/
structure Table246 where
  rowLookup : ℕ → ℕ → Option RowEntry246
  qLookup : ℕ → Option (List (ℕ × ℕ))
  oddPrimes : List ℕ
  xCands : List ℕ

/-- Soundness predicate for a `Table246` (certified purely via `SplitRowPrimesCert` + `by decide`). -/
structure Table246Sound (T : Table246) : Prop where
  hRow : ∀ p a e, T.rowLookup p a = some e →
    (e.pf.map Prod.fst).Nodup ∧
    (if e.isPure then
      Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)] ∧
      -- Zero-merger table guards:
      -- (1) every assigned pure `r4` row has `σ(p^4) < σ(19^6)` (no side-leaf merges into it);
      -- (2) no assigned pure `r6` row can equal `σ(y^4)` for any prime `y ≥ 3` (cannot be a side-leaf)!
      (a = 4 → sigmaPow p 4 < sigmaPow 19 6) ∧
      (a = 6 → ∀ y, Nat.Prime y → 3 ≤ y → sigmaPow p 6 ≠ sigmaPow y 4)
    else
      ¬ Nat.Prime (sigmaPow p a) ∧
      ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a)
  hQ : ∀ p pf, T.qLookup p = some pf →
    (pf.map Prod.fst).Nodup ∧
    ∀ fm ∈ pf, Nat.Prime fm.1 ∧ 3 ≤ fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ p + 1
  hPred200 : ∀ q, Nat.Prime q → q ≤ 200 → q ≠ 13 → q ≠ 31 → ∀ u, Nat.Prime u → 3 ≤ u →
    sigmaPow u 2 ≠ q ∧ sigmaPow u 4 ≠ q ∧ sigmaPow u 6 ≠ q
  hPred13 : ∀ u, Nat.Prime u → 3 ≤ u →
    (sigmaPow u 2 = 13 → u = 3) ∧ sigmaPow u 4 ≠ 13 ∧ sigmaPow u 6 ≠ 13
  hPred31 : ∀ u, Nat.Prime u → 3 ≤ u →
    (sigmaPow u 2 = 31 → u = 5) ∧ sigmaPow u 4 ≠ 31 ∧ sigmaPow u 6 ≠ 31
  hOddPrimes_sorted : T.oddPrimes.Pairwise (· < ·)
  hOddPrimes_complete : ∀ p, Nat.Prime p → 3 ≤ p → p ≤ 109 → p ∈ T.oddPrimes
  hOddPrimes_ge3 : ∀ p ∈ T.oddPrimes, 3 ≤ p
  hOddPrimes_le109 : ∀ p ∈ T.oddPrimes, p ≤ 109
  hXCands_sorted : T.xCands.Pairwise (· < ·)
  hXCands_complete : ∀ p, Nat.Prime p → 19 ≤ p → p % 5 = 4 → p ≤ 109 → p ∈ T.xCands
  hXCands_ge19 : ∀ p ∈ T.xCands, 19 ≤ p
  hXCands_le109 : ∀ p ∈ T.xCands, p ≤ 109

/-- Search state tracked through the `{2, 4, 6}` refutation tree. -/
structure State246 where
  inN : List (ℕ × Role246)
  outN : List ℕ
  pureTo : List ℕ
  col : List (ℕ × ℕ)
  splits : ℕ
  hasQ : Bool

def initState246 : State246 := ⟨[], [], [], [], 0, false⟩

def lookupRole246 (inN : List (ℕ × Role246)) (p : ℕ) : Option Role246 :=
  (inN.find? fun pr => pr.1 == p).map Prod.snd

def lookupCol246 (col : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  match col.find? fun pr => pr.1 == p with
  | some (_, v) => v
  | none => 0

def addCol246 (col : List (ℕ × ℕ)) (pf : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pf.foldl (fun acc (f, m) =>
    if acc.any fun pr => pr.1 == f then
      acc.map fun pr => if pr.1 == f then (f, pr.2 + m) else pr
    else (f, m) :: acc) col

def ensureInN246 (inN : List (ℕ × Role246)) (ps : List ℕ) : List (ℕ × Role246) :=
  ps.foldl (fun acc f => if acc.any fun pr => pr.1 == f then acc else (f, .none) :: acc) inN

def setRole246 (inN : List (ℕ × Role246)) (p : ℕ) (r : Role246) : List (ℕ × Role246) :=
  inN.map fun pr => if pr.1 == p then (p, r) else pr

def geom2 (p : ℕ) : ℕ := p * p + p + 1
def geom4 (p : ℕ) : ℕ := p ^ 4 + p ^ 3 + p ^ 2 + p + 1
def geom5 (p : ℕ) : ℕ := p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1
def geom6 (p : ℕ) : ℕ := p ^ 6 + p ^ 5 + p ^ 4 + p ^ 3 + p ^ 2 + p + 1

def roleLBFrac246 (hasQ : Bool) (p : ℕ) : Role246 → ℕ × ℕ
  | .rQ1 | .rQ => (p + 1, p)
  | .rQ5 => (geom5 p, p ^ 5)
  | .r2 => (geom2 p, p ^ 2)
  | .r4 => (geom4 p, p ^ 4)
  | .r6 => (geom6 p, p ^ 6)
  | .none => if !hasQ && p % 4 == 1 then (p + 1, p) else (geom2 p, p ^ 2)

/-- Structurally recursive binary search for a safe lower bound `k ≥ 19` with
`k = 19 ∨ 2 * (k - 1)^6 ≤ v^4`. -/
def sideLeafLBStep (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi + 1) / 2
      if 2 * (mid - 1) ^ 6 ≤ v ^ 4 then sideLeafLBStep v fuel mid hi
      else sideLeafLBStep v fuel lo (mid - 1)
    else lo

def sideLeafLBFromVal (v : ℕ) : ℕ :=
  if v ^ 4 < 2 * 19 ^ 6 then 19
  else sideLeafLBStep v 40 19 (max 20 v)

/-- Effective lower bound on any side-leaf merging onto a spine starting at `w`:
if `w` itself cannot be a degree-4 merger vertex (`w < 13 ∨ w % 7 ≠ 6 ∨ w % 5 = 1`),
any merger occurs at or after `w^2 + w + 1`! -/
def sideLeafLB (w : ℕ) : ℕ :=
  let wEff := if 13 ≤ w && w % 7 == 6 && w % 5 != 1 then w else w * w + w + 1
  sideLeafLBFromVal wEff

/-- Minimum available unseen side-leaf candidate `x ≥ 19, x ≡ 4 (mod 5)` (or `110` if all `≤ 109` excluded). -/
def minAvailX (T : Table246) (st : State246) : ℕ :=
  match T.xCands.find? fun x => !(st.inN.any fun pr => pr.1 == x) && !st.outN.contains x with
  | some x => x
  | none => 110

def pathUBFrac246 (p : ℕ) : ℕ × ℕ := (p * (p * p + p), (p - 1) * (p * p + p - 1))

def catPathUBFrac (w xMin : ℕ) : ℕ × ℕ :=
  let xLb := max xMin (sideLeafLB w)
  let (pn, pd) := pathUBFrac246 w
  (pn * (xLb - 1), pd * (xLb - 2))

def roleUBFrac246 (xMin : ℕ) (p : ℕ) : Role246 → ℕ × ℕ
  | .rQ1 => (p + 1, p)
  | .rQ | .rQ5 => (p, p - 1)
  | .r2 => (geom2 p, p ^ 2)
  | .r4 => (geom4 p, p ^ 4)
  | .r6 => (geom6 p, p ^ 6)
  | .none => catPathUBFrac p xMin

/-- Sound lower-bound predicate for known spine heads in `st.inN`. -/
def isKnownSpineHead (st : State246) (p : ℕ) (r : Role246) : Bool :=
  if st.pureTo.contains p then false
  else if 19 ≤ p && p % 5 == 4 && r == .none then false
  else if 200 < p then false
  else if p == 13 then
    st.outN.contains 3 ||
      match lookupRole246 st.inN 3 with
      | some .r4 | some .r6 | some .rQ1 | some .rQ5 | some .rQ => true
      | _ => false
  else if p == 31 then
    st.outN.contains 5 ||
      match lookupRole246 st.inN 5 with
      | some .r4 | some .r6 | some .rQ1 | some .rQ5 | some .rQ => true
      | _ => false
  else true

def countSpineHeads (st : State246) : ℕ :=
  (st.inN.filter fun pr => isKnownSpineHead st pr.1 pr.2).length

def checkColLeaf246 (st : State246) (p : ℕ) : Bool :=
  match lookupRole246 st.inN p with
  | some .r2 => 2 < lookupCol246 st.col p
  | some .r4 => 4 < lookupCol246 st.col p
  | some .r6 => 6 < lookupCol246 st.col p
  | some .rQ1 => 1 < lookupCol246 st.col p
  | _ => false

def checkLBLeaf246 (st : State246) : Bool :=
  let (num, den) := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
    let (n, d) := roleLBFrac246 st.hasQ pr.1 pr.2
    (acc.1 * n, acc.2 * d)) (1, 1)
  2 * den < num

def checkCompLeaf246 (st : State246) : Bool :=
  let cHeads := countSpineHeads st
  let cEnds := st.splits + (if st.hasQ then 1 else 0)
  3 < max cHeads cEnds

def takeAvail246 (T : Table246) (st : State246) (r : ℕ) : List ℕ :=
  (T.oddPrimes.filter fun q => !(st.inN.any fun pr => pr.1 == q) && !st.outN.contains q).take r

def checkUBLeaf246 (T : Table246) (st : State246) : Bool :=
  let cHeads := countSpineHeads st
  if 3 < cHeads then false
  else
    let rRem := 3 - cHeads
    let avail := takeAvail246 T st rRem
    if avail.length != rRem then false
    else
      let xMin := minAvailX T st
      let (n1, d1) := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
        let (n, d) := roleUBFrac246 xMin pr.1 pr.2
        (acc.1 * n, acc.2 * d)) (1, 1)
      let (n2, d2) := avail.foldl (fun (acc : ℕ × ℕ) q =>
        let (pn, pd) := pathUBFrac246 q
        (acc.1 * pn * (xMin - 1), acc.2 * pd * (xMin - 2))) (n1, d1)
      n2 < 2 * d2

/-- Compact refutation tree ADT for `B-SPLIT-246`. -/
inductive Cert246 where
  | leafCol (p : ℕ)
  | leafLB
  | leafComp
  | leafUB
  | brInOut (p : ℕ) (tIn tOut : Cert246)
  | brRole (p : ℕ) (o2 o4 o6 oQ1 oQ5 oQ : Option Cert246)

inductive StepRes246 where
  | pruned
  | ok (st : State246)
  | missing

def stepReg246 (T : Table246) (st : State246) (p a : ℕ) (r : Role246) : StepRes246 :=
  if a < lookupCol246 st.col p then .pruned
  else match T.rowLookup p a with
  | none => .missing
  | some e =>
    if !e.isPure && 2 < st.splits + 1 then .pruned
    else if e.pf.any fun fm => st.outN.contains fm.1 then .pruned
    else
      let in1 := setRole246 st.inN p r
      let in2 := ensureInN246 in1 (e.pf.map Prod.fst)
      let col2 := addCol246 st.col e.pf
      let pure2 := if e.isPure then (e.pf.map Prod.fst) ++ st.pureTo else st.pureTo
      let sp2 := if e.isPure then st.splits else st.splits + 1
      .ok ⟨in2, st.outN, pure2, col2, sp2, st.hasQ⟩

def stepEuler246 (T : Table246) (st : State246) (p : ℕ) (r : Role246) : StepRes246 :=
  if st.hasQ || p % 4 != 1 then .pruned
  else if r == .rQ1 && 1 < lookupCol246 st.col p then .pruned
  else match T.qLookup p with
  | none => .missing
  | some pf =>
    if pf.any fun fm => st.outN.contains fm.1 then .pruned
    else
      let in1 := setRole246 st.inN p r
      let in2 := ensureInN246 in1 (pf.map Prod.fst)
      let col2 := addCol246 st.col pf
      .ok ⟨in2, st.outN, st.pureTo, col2, st.splits, true⟩

/-- Pure executable refutation checker (reduces directly in Lean 4 kernel via `by decide`!). -/
def checkCert246 (T : Table246) (st : State246) : Cert246 → Bool
  | .leafCol p => checkColLeaf246 st p
  | .leafLB => checkLBLeaf246 st
  | .leafComp => checkCompLeaf246 st
  | .leafUB => checkUBLeaf246 T st
  | .brInOut p tIn tOut =>
    if st.inN.any (fun pr => pr.1 == p) || st.outN.contains p then false
    else
      checkCert246 T { st with inN := (p, .none) :: st.inN } tIn &&
      checkCert246 T { st with outN := p :: st.outN } tOut
  | .brRole p o2 o4 o6 oQ1 oQ5 oQ =>
    if lookupRole246 st.inN p != some .none then false
    else
      let ok2 := match stepReg246 T st p 2 .r2, o2 with
        | .pruned, _ => true
        | .ok st2, some t2 => checkCert246 T st2 t2
        | _, _ => false
      let ok4 := match stepReg246 T st p 4 .r4, o4 with
        | .pruned, _ => true
        | .ok st4, some t4 => checkCert246 T st4 t4
        | _, _ => false
      let ok6 := match stepReg246 T st p 6 .r6, o6 with
        | .pruned, _ => true
        | .ok st6, some t6 => checkCert246 T st6 t6
        | _, _ => false
      let okQ :=
        if st.hasQ || p % 4 != 1 then true
        else if p ≤ 13 then
          (match stepEuler246 T st p .rQ1, oQ1 with
           | .pruned, _ => true
           | .ok st1, some t1 => checkCert246 T st1 t1
           | _, _ => false) &&
          (match stepEuler246 T st p .rQ5, oQ5 with
           | .pruned, _ => true
           | .ok st5, some t5 => checkCert246 T st5 t5
           | _, _ => false)
        else
          match stepEuler246 T st p .rQ, oQ with
          | .pruned, _ => true
          | .ok stq, some tq => checkCert246 T stq tq
          | _, _ => false
      ok2 && ok4 && ok6 && okQ

end OddPerfect.Paper.BSplit246Verifier

end
