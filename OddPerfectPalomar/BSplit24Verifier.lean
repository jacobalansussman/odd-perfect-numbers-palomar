module

public import Mathlib.Tactic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import OddPerfectPalomar.SplitRowCert
public import OddPerfectPalomar.BSplit24Core

@[expose] public section

open scoped BigOperators
open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.BSplit24
open OddPerfect.Paper.BSplit24.OPN24

namespace OddPerfect.Paper.BSplit24Verifier

/-- Assigned role of a prime in the branch-and-bound search state. -/
inductive Role24 where
  | none | r2 | r4 | rQ1 | rQ5 | rQ
  deriving DecidableEq

def Role24.isQ : Role24 → Bool
  | .rQ1 | .rQ5 | .rQ => true
  | _ => false

def Role24.isReg : Role24 → Bool
  | .r2 | .r4 => true
  | _ => false

def Role24.isAssigned : Role24 → Bool
  | .none => false
  | _ => true

/-- Verified entry for a single regular row `(p, a)` (`a ∈ {2, 4}`). -/
structure RowEntry where
  isPure : Bool
  pf : List (ℕ × ℕ)
  wit : ℕ  -- if `isPure = false`, nontrivial divisor `1 < wit < sigmaPow p a` witnessing compositeness

/-- Abstract arithmetic lookup table supplied by the concrete certificate module. -/
structure Table24 where
  rowLookup : ℕ → ℕ → Option RowEntry
  qLookup : ℕ → Option (List (ℕ × ℕ))
  predFree : List ℕ
  oddPrimes : List ℕ

/-- Soundness predicate for a `Table24` (certified purely via `SplitRowPrimesCert` + `by decide`). -/
structure Table24Sound (T : Table24) : Prop where
  hRow : ∀ p a e, T.rowLookup p a = some e →
    (e.pf.map Prod.fst).Nodup ∧
    (if e.isPure then
      Nat.Prime (sigmaPow p a) ∧ e.pf = [(sigmaPow p a, 1)]
    else
      ¬ Nat.Prime (sigmaPow p a) ∧
      ∀ fm ∈ e.pf, Nat.Prime fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ sigmaPow p a)
  hQ : ∀ p pf, T.qLookup p = some pf →
    (pf.map Prod.fst).Nodup ∧
    ∀ fm ∈ pf, Nat.Prime fm.1 ∧ 3 ≤ fm.1 ∧ 1 ≤ fm.2 ∧ fm.1 ^ fm.2 ∣ p + 1
  hPredFree : ∀ q ∈ T.predFree, ∀ u, Nat.Prime u → 3 ≤ u → sigmaPow u 2 ≠ q ∧ sigmaPow u 4 ≠ q
  hPred31 : ∀ u, 3 ≤ u → (sigmaPow u 2 = 31 → u = 5) ∧ sigmaPow u 4 ≠ 31
  hOddPrimes_sorted : T.oddPrimes.Pairwise (· < ·)
  hOddPrimes_complete : ∀ p, Nat.Prime p → 3 ≤ p → p ≤ 421 → p ∈ T.oddPrimes
  hOddPrimes_ge3 : ∀ p ∈ T.oddPrimes, 3 ≤ p
  hOddPrimes_le421 : ∀ p ∈ T.oddPrimes, p ≤ 421

/-- Search state tracked through the refutation tree. -/
structure State24 where
  inN : List (ℕ × Role24)
  outN : List ℕ
  pureTo : List ℕ
  col : List (ℕ × ℕ)
  splits : ℕ
  hasQ : Bool

def initState24 : State24 := ⟨[], [], [], [], 0, false⟩

def lookupRole (inN : List (ℕ × Role24)) (p : ℕ) : Option Role24 :=
  (inN.find? fun pr => pr.1 == p).map Prod.snd

def lookupCol (col : List (ℕ × ℕ)) (p : ℕ) : ℕ :=
  match col.find? fun pr => pr.1 == p with
  | some (_, v) => v
  | none => 0

def addCol (col : List (ℕ × ℕ)) (pf : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  pf.foldl (fun acc (f, m) =>
    if acc.any fun pr => pr.1 == f then
      acc.map fun pr => if pr.1 == f then (f, pr.2 + m) else pr
    else (f, m) :: acc) col

def ensureInN (inN : List (ℕ × Role24)) (ps : List ℕ) : List (ℕ × Role24) :=
  ps.foldl (fun acc f => if acc.any fun pr => pr.1 == f then acc else (f, .none) :: acc) inN

def setRole (inN : List (ℕ × Role24)) (p : ℕ) (r : Role24) : List (ℕ × Role24) :=
  inN.map fun pr => if pr.1 == p then (p, r) else pr

def geom2 (p : ℕ) : ℕ := p * p + p + 1
def geom4 (p : ℕ) : ℕ := p * p * p * p + p * p * p + p * p + p + 1
def geom5 (p : ℕ) : ℕ := p * p * p * p * p + p * p * p * p + p * p * p + p * p + p + 1

def roleLBFrac (hasQ : Bool) (p : ℕ) : Role24 → ℕ × ℕ
  | .rQ1 | .rQ => (p + 1, p)
  | .rQ5 => (geom5 p, p ^ 5)
  | .r2 => (geom2 p, p ^ 2)
  | .r4 => (geom4 p, p ^ 4)
  | .none => if !hasQ && p % 4 == 1 then (p + 1, p) else (geom2 p, p ^ 2)

def roleUBFrac (p : ℕ) : Role24 → ℕ × ℕ
  | .rQ1 => (p + 1, p)
  | .rQ | .rQ5 => (p, p - 1)
  | .r2 => (geom2 p, p ^ 2)
  | .r4 => (geom4 p, p ^ 4)
  | .none => (p * (p * p + p), (p - 1) * (p * p + p - 1))

def pathUBFrac (p : ℕ) : ℕ × ℕ := (p * (p * p + p), (p - 1) * (p * p + p - 1))

def isKnownHead (T : Table24) (st : State24) (p : ℕ) : Bool :=
  if st.pureTo.contains p then false
  else if T.predFree.contains p then true
  else if p == 31 then
    st.outN.contains 5 ||
      match lookupRole st.inN 5 with
      | some .r4 | some .rQ1 | some .rQ5 | some .rQ => true
      | _ => false
  else false

def countHeads (T : Table24) (st : State24) : ℕ :=
  (st.inN.filter fun pr => isKnownHead T st pr.1).length

def checkColLeaf (st : State24) (p : ℕ) : Bool :=
  match lookupRole st.inN p with
  | some .r2 => 2 < lookupCol st.col p
  | some .r4 => 4 < lookupCol st.col p
  | some .rQ1 => 1 < lookupCol st.col p
  | _ => false

def checkLBLeaf (st : State24) : Bool :=
  let (num, den) := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
    let (n, d) := roleLBFrac st.hasQ pr.1 pr.2
    (acc.1 * n, acc.2 * d)) (1, 1)
  2 * den < num

def checkCompLeaf (T : Table24) (st : State24) : Bool :=
  let cHeads := countHeads T st
  let cEnds := st.splits + (if st.hasQ then 1 else 0)
  4 < max cHeads cEnds

def takeAvail (T : Table24) (st : State24) (r : ℕ) : List ℕ :=
  (T.oddPrimes.filter fun q => !(st.inN.any fun pr => pr.1 == q) && !st.outN.contains q).take r

def checkUBLeaf (T : Table24) (st : State24) : Bool :=
  let cHeads := countHeads T st
  let rRem := 4 - cHeads
  let avail := takeAvail T st rRem
  if avail.length != rRem then false
  else
    let (n1, d1) := st.inN.foldl (fun (acc : ℕ × ℕ) pr =>
      let (n, d) := roleUBFrac pr.1 pr.2
      (acc.1 * n, acc.2 * d)) (1, 1)
    let (n2, d2) := avail.foldl (fun (acc : ℕ × ℕ) q =>
      let (n, d) := pathUBFrac q
      (acc.1 * n, acc.2 * d)) (n1, d1)
    n2 < 2 * d2

/-- Compact refutation tree ADT for `B-SPLIT-24`. -/
inductive Cert24 where
  | leafCol (p : ℕ)
  | leafLB
  | leafComp
  | leafUB
  | brInOut (p : ℕ) (tIn tOut : Cert24)
  | brRole (p : ℕ) (o2 o4 oQ1 oQ5 oQ : Option Cert24)

/-- Three-way step outcome ensuring missing table entries ALWAYS fail `checkCert24`! -/
inductive StepRes where
  | pruned
  | ok (st : State24)
  | missing

def stepReg (T : Table24) (st : State24) (p a : ℕ) (r : Role24) : StepRes :=
  if a < lookupCol st.col p then .pruned
  else match T.rowLookup p a with
  | none => .missing
  | some e =>
    if !e.isPure && 3 < st.splits + 1 then .pruned
    else if e.pf.any fun fm => st.outN.contains fm.1 then .pruned
    else
      let in1 := setRole st.inN p r
      let in2 := ensureInN in1 (e.pf.map Prod.fst)
      let col2 := addCol st.col e.pf
      let pure2 := if e.isPure then (e.pf.map Prod.fst) ++ st.pureTo else st.pureTo
      let sp2 := if e.isPure then st.splits else st.splits + 1
      .ok ⟨in2, st.outN, pure2, col2, sp2, st.hasQ⟩

def stepEuler (T : Table24) (st : State24) (p : ℕ) (r : Role24) : StepRes :=
  if st.hasQ || p % 4 != 1 then .pruned
  else if r == .rQ1 && 1 < lookupCol st.col p then .pruned
  else match T.qLookup p with
  | none => .missing
  | some pf =>
    if pf.any fun fm => st.outN.contains fm.1 then .pruned
    else
      let in1 := setRole st.inN p r
      let in2 := ensureInN in1 (pf.map Prod.fst)
      let col2 := addCol st.col pf
      .ok ⟨in2, st.outN, st.pureTo, col2, st.splits, true⟩

/-- Pure executable refutation checker (reduces directly in Lean 4 kernel via `by decide`!). -/
def checkCert24 (T : Table24) (st : State24) : Cert24 → Bool
  | .leafCol p => checkColLeaf st p
  | .leafLB => checkLBLeaf st
  | .leafComp => checkCompLeaf T st
  | .leafUB => checkUBLeaf T st
  | .brInOut p tIn tOut =>
    if st.inN.any (fun pr => pr.1 == p) || st.outN.contains p then false
    else
      checkCert24 T { st with inN := (p, .none) :: st.inN } tIn &&
      checkCert24 T { st with outN := p :: st.outN } tOut
  | .brRole p o2 o4 oQ1 oQ5 oQ =>
    if lookupRole st.inN p != some .none then false
    else
      let ok2 := match stepReg T st p 2 .r2, o2 with
        | .pruned, _ => true
        | .ok st2, some t2 => checkCert24 T st2 t2
        | _, _ => false
      let ok4 := match stepReg T st p 4 .r4, o4 with
        | .pruned, _ => true
        | .ok st4, some t4 => checkCert24 T st4 t4
        | _, _ => false
      let okQ :=
        if st.hasQ || p % 4 != 1 then true
        else if p ≤ 13 then
          (match stepEuler T st p .rQ1, oQ1 with
           | .pruned, _ => true
           | .ok st1, some t1 => checkCert24 T st1 t1
           | _, _ => false) &&
          (match stepEuler T st p .rQ5, oQ5 with
           | .pruned, _ => true
           | .ok st5, some t5 => checkCert24 T st5 t5
           | _, _ => false)
        else
          match stepEuler T st p .rQ, oQ with
          | .pruned, _ => true
          | .ok stq, some tq => checkCert24 T stq tq
          | _, _ => false
      ok2 && ok4 && okQ

end OddPerfect.Paper.BSplit24Verifier

end
