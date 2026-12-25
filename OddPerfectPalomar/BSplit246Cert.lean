module

public import Mathlib.Tactic
public import OddPerfectPalomar.SplitRowPrimesCert
public import OddPerfectPalomar.BSplit246Verifier

@[expose] public section

open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.SplitRowPrimes
open OddPerfect.Paper.BSplit246Verifier

namespace OddPerfect.Paper.BSplit246Cert

def rowLookup246 (p a : ℕ) : Option RowEntry246 :=
  match p, a with
  | 3, 2 => some ⟨true, [(13, 1)], 0⟩
  | 3, 4 => some ⟨false, [(11, 2)], 11⟩
  | 3, 6 => some ⟨true, [(1093, 1)], 0⟩
  | 5, 2 => some ⟨true, [(31, 1)], 0⟩
  | 5, 4 => some ⟨false, [(11, 1), (71, 1)], 11⟩
  | 5, 6 => some ⟨true, [(19531, 1)], 0⟩
  | 7, 2 => some ⟨false, [(3, 1), (19, 1)], 3⟩
  | 7, 4 => some ⟨true, [(2801, 1)], 0⟩
  | 7, 6 => some ⟨false, [(29, 1)], 29⟩
  | 11, 2 => some ⟨false, [(7, 1), (19, 1)], 7⟩
  | 11, 4 => some ⟨false, [(5, 1)], 5⟩
  | 11, 6 => some ⟨false, [(43, 1)], 43⟩
  | 13, 2 => some ⟨false, [(3, 1), (61, 1)], 3⟩
  | 13, 4 => some ⟨true, [(30941, 1)], 0⟩
  | 13, 6 => some ⟨true, [(5229043, 1)], 0⟩
  | 17, 2 => some ⟨true, [(307, 1)], 0⟩
  | 17, 4 => some ⟨true, [(88741, 1)], 0⟩
  | 17, 6 => some ⟨true, [(25646167, 1)], 0⟩
  | 19, 2 => some ⟨false, [(3, 1), (127, 1)], 3⟩
  | 19, 4 => some ⟨false, [(151, 1)], 151⟩
  | 19, 6 => some ⟨false, [], 701⟩
  | 23, 2 => some ⟨false, [(7, 1), (79, 1)], 7⟩
  | 23, 4 => some ⟨true, [(292561, 1)], 0⟩
  | 23, 6 => some ⟨false, [(29, 1)], 29⟩
  | 29, 2 => some ⟨false, [(13, 1), (67, 1)], 13⟩
  | 29, 4 => some ⟨true, [(732541, 1)], 0⟩
  | 29, 6 => some ⟨false, [(7, 1)], 7⟩
  | 31, 2 => some ⟨false, [(3, 1), (331, 1)], 3⟩
  | 31, 4 => some ⟨false, [(5, 1), (11, 1)], 5⟩
  | 31, 6 => some ⟨true, [(917087137, 1)], 0⟩
  | 37, 2 => some ⟨false, [(3, 1), (7, 1), (67, 1)], 3⟩
  | 37, 4 => some ⟨false, [(11, 1), (41, 1)], 11⟩
  | 37, 6 => some ⟨false, [(71, 1)], 71⟩
  | 47, 2 => some ⟨false, [(37, 1), (61, 1)], 37⟩
  | 47, 4 => some ⟨false, [(11, 1), (31, 1)], 11⟩
  | 47, 6 => some ⟨false, [(43, 1)], 43⟩
  | 53, 2 => some ⟨false, [(7, 1), (409, 1)], 7⟩
  | 53, 4 => some ⟨false, [(11, 1), (131, 1)], 11⟩
  | 53, 6 => some ⟨false, [(29, 1)], 29⟩
  | 59, 2 => some ⟨true, [(3541, 1)], 0⟩
  | 59, 4 => some ⟨false, [(11, 1), (41, 1), (151, 1), (181, 1)], 11⟩
  | 59, 6 => some ⟨false, [(43, 1), (281, 1)], 43⟩
  | 61, 2 => some ⟨false, [(3, 1), (13, 1), (97, 1)], 3⟩
  | 61, 4 => some ⟨false, [(5, 1), (131, 1)], 5⟩
  | 61, 6 => some ⟨true, [(52379047267, 1)], 0⟩
  | 79, 2 => some ⟨false, [(3, 1), (7, 2), (43, 1)], 3⟩
  | 79, 4 => some ⟨true, [(39449441, 1)], 0⟩
  | 79, 6 => some ⟨false, [(281, 1), (337, 1)], 281⟩
  | 83, 2 => some ⟨false, [(19, 1), (367, 1)], 19⟩
  | 83, 4 => some ⟨true, [(48037081, 1)], 0⟩
  | 83, 6 => some ⟨false, [(29, 1)], 29⟩
  | 89, 2 => some ⟨true, [(8011, 1)], 0⟩
  | 89, 4 => some ⟨false, [(131, 1)], 131⟩
  | 89, 6 => some ⟨true, [(502628805631, 1)], 0⟩
  | 307, 2 => some ⟨false, [(3, 1), (43, 1)], 3⟩
  | 307, 4 => some ⟨false, [], 1051⟩
  | 307, 6 => some ⟨false, [], 659⟩
  | _, _ => none

def qLookup246 (p : ℕ) : Option (List (ℕ × ℕ)) :=
  match p with
  | 5 => some [(3, 1)]
  | 13 => some [(7, 1)]
  | 17 => some [(3, 2)]
  | 29 => some [(3, 1), (5, 1)]
  | 37 => some [(19, 1)]
  | 53 => some [(3, 3)]
  | 61 => some [(31, 1)]
  | 89 => some [(3, 2), (5, 1)]
  | _ => none

def oddPrimesList109 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]
def xCandsList109 : List ℕ := [19, 29, 59, 79, 89, 109]

def table246 : Table246 := ⟨rowLookup246, qLookup246, oddPrimesList109, xCandsList109⟩

/-- Concrete 538-node caterpillar refutation certificate for `B-SPLIT-246` (`b ≥ 3` on `{2, 4, 6}`-OPNs). -/
def bsplit246Cert : Cert246 :=
  .brInOut 3 (.brRole 3 (some (.brRole 13 (some (.brRole 61 (some (.leafUB)) (some (.leafComp)) (some (.brInOut 5 (.brRole 5 (some (.leafLB)) (some (.leafLB)) (some (.leafUB)) (some (.leafUB)) (some (.leafUB)) (none)) (.brInOut 7 (.brRole 7 (some (.brRole 19 (none) (none) (none) (none) (none) (none))) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))) (none) (none) (some (.brRole 31 (some (.brInOut 5 (.leafLB) (.leafUB))) (some (.leafLB)) (some (.brInOut 5 (.leafLB) (.leafUB))) (none) (none) (none))))) (some (.brInOut 5 (.brRole 5 (some (.leafLB)) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.brRole 47 (none) (none) (none) (none) (none) (none)) (.brInOut 53 (.brRole 53 (none) (none) (none) (none) (none) (some (.leafCol 3))) (.brInOut 59 (.brRole 59 (some (.leafUB)) (none) (none) (none) (none) (none)) (.brInOut 61 (.leafUB) (.brInOut 67 (.leafUB) (.brInOut 71 (.leafUB) (.brInOut 73 (.leafUB) (.brInOut 79 (.brRole 79 (none) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 83 (.brRole 83 (none) (some (.leafUB)) (none) (none) (none) (none)) (.brInOut 89 (.brRole 89 (some (.leafUB)) (some (.leafComp)) (some (.leafUB)) (none) (none) (some (.leafUB))) (.leafUB)))))))))))))))))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.brRole 17 (some (.leafLB)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.brInOut 23 (.brRole 23 (none) (some (.leafUB)) (some (.leafLB)) (none) (none) (none)) (.brInOut 29 (.brRole 29 (some (.leafComp)) (some (.leafUB)) (none) (none) (none) (none)) (.leafUB)))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.brRole 47 (none) (none) (none) (none) (none) (none)) (.brInOut 53 (.brRole 53 (none) (none) (none) (none) (none) (none)) (.brInOut 59 (.brRole 59 (some (.leafUB)) (none) (none) (none) (none) (none)) (.brInOut 61 (.leafUB) (.brInOut 67 (.leafUB) (.brInOut 71 (.leafUB) (.brInOut 73 (.leafUB) (.brInOut 79 (.brRole 79 (none) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 83 (.brRole 83 (none) (some (.leafUB)) (none) (none) (none) (none)) (.brInOut 89 (.brRole 89 (some (.leafUB)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))))))))))))))))))))) (none)) (.brInOut 7 (.brRole 7 (some (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 11 (.leafLB) (.brInOut 17 (.leafUB) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (some (.brRole 29 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (none) (none) (none)) (.brInOut 11 (.brRole 11 (none) (none) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (some (.brInOut 5 (.brRole 5 (some (.leafLB)) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.brRole 47 (none) (none) (none) (none) (none) (none)) (.brInOut 53 (.brRole 53 (none) (none) (none) (none) (none) (some (.leafCol 3))) (.brInOut 59 (.brRole 59 (some (.leafUB)) (none) (none) (none) (none) (none)) (.brInOut 61 (.leafUB) (.brInOut 67 (.leafUB) (.brInOut 71 (.leafUB) (.brInOut 73 (.leafUB) (.brInOut 79 (.brRole 79 (none) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 83 (.brRole 83 (none) (some (.leafUB)) (none) (none) (none) (none)) (.brInOut 89 (.brRole 89 (some (.leafUB)) (some (.leafComp)) (some (.leafUB)) (none) (none) (some (.leafUB))) (.leafUB)))))))))))))))))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.brRole 17 (some (.leafLB)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.brInOut 23 (.brRole 23 (none) (some (.leafUB)) (some (.leafLB)) (none) (none) (none)) (.brInOut 29 (.brRole 29 (some (.leafComp)) (some (.leafUB)) (none) (none) (none) (none)) (.leafUB)))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.brRole 47 (none) (none) (none) (none) (none) (none)) (.brInOut 53 (.brRole 53 (none) (none) (none) (none) (none) (none)) (.brInOut 59 (.brRole 59 (some (.leafUB)) (none) (none) (none) (none) (none)) (.brInOut 61 (.leafUB) (.brInOut 67 (.leafUB) (.brInOut 71 (.leafUB) (.brInOut 73 (.leafUB) (.brInOut 79 (.brRole 79 (none) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 83 (.brRole 83 (none) (some (.leafUB)) (none) (none) (none) (none)) (.brInOut 89 (.brRole 89 (some (.leafUB)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))))))))))))))))))))) (none)) (.brInOut 7 (.brRole 7 (some (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 11 (.leafLB) (.brInOut 17 (.leafUB) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (some (.brRole 29 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (none) (none) (none)) (.brInOut 11 (.brRole 11 (none) (none) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (some (.brRole 7 (some (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 5 (.leafLB) (.brInOut 11 (.brRole 11 (some (.leafLB)) (none) (some (.leafLB)) (none) (none) (none)) (.brInOut 17 (.leafUB) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))))) (some (.brRole 29 (some (.leafCol 13)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (none) (none) (none))) (some (.brRole 7 (some (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 5 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 17 (.leafUB) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))))) (some (.brRole 29 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (none) (none) (none))) (none))) (some (.brRole 11 (some (.leafLB)) (some (.brRole 5 (some (.leafLB)) (none) (some (.leafLB)) (some (.leafUB)) (some (.leafLB)) (none))) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 5 (.brRole 5 (some (.brRole 31 (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 13 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.brRole 29 (none) (some (.leafUB)) (none) (none) (none) (some (.leafUB))) (.brInOut 37 (.brRole 37 (none) (none) (some (.leafLB)) (none) (none) (none)) (.brInOut 41 (.leafUB) (.brInOut 43 (.leafUB) (.brInOut 47 (.leafUB) (.brInOut 53 (.leafUB) (.leafUB)))))))))))))) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 13 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.brRole 29 (none) (some (.leafUB)) (none) (none) (none) (some (.leafUB))) (.brInOut 37 (.leafUB) (.brInOut 41 (.leafUB) (.brInOut 43 (.leafUB) (.brInOut 47 (.leafUB) (.leafUB))))))))))))) (none) (none) (none))) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 13 (.leafLB) (.brInOut 17 (.brRole 17 (some (.brRole 307 (some (.leafLB)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (some (.leafUB)) (some (.leafUB)) (none) (none) (some (.leafUB))) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.brInOut 23 (.leafUB) (.brInOut 29 (.brRole 29 (none) (some (.leafUB)) (none) (none) (none) (some (.leafUB))) (.leafUB))))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.brRole 11 (none) (some (.leafUB)) (some (.leafLB)) (none) (none) (none)) (.brInOut 13 (.brRole 13 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 17 (.leafUB) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.leafUB))))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brInOut 13 (.leafLB) (.brInOut 17 (.brRole 17 (some (.brRole 307 (some (.leafLB)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none)) (.brInOut 23 (.leafUB) (.brInOut 29 (.brRole 29 (none) (some (.leafUB)) (none) (none) (none) (none)) (.leafUB))))))))) (none)) (.brInOut 7 (.brRole 7 (some (.brRole 19 (some (.leafComp)) (some (.leafComp)) (some (.leafUB)) (none) (none) (none))) (some (.brInOut 11 (.brRole 11 (some (.leafLB)) (none) (some (.leafComp)) (none) (none) (none)) (.brInOut 13 (.brRole 13 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (some (.leafUB)) (some (.leafUB)) (none)) (.leafUB)))) (some (.brRole 29 (some (.leafComp)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none))) (none) (none) (none)) (.brInOut 11 (.brRole 11 (none) (none) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (none) (none) (none)) (.brInOut 5 (.brRole 5 (some (.leafUB)) (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.leafUB))

set_option maxRecDepth 4096 in

theorem bsplit246_cert_valid : checkCert246 table246 initState246 bsplit246Cert = true := by
  decide

end OddPerfect.Paper.BSplit246Cert

end
