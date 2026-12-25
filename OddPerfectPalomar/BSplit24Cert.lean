module

public import Mathlib.Tactic
public import OddPerfectPalomar.SplitRowPrimesCert
public import OddPerfectPalomar.BSplit24Verifier

@[expose] public section

open OddPerfect.Paper.SplitRowCert
open OddPerfect.Paper.SplitRowPrimes
open OddPerfect.Paper.BSplit24Verifier

namespace OddPerfect.Paper.BSplit24Cert

def rowLookup24 (p a : ℕ) : Option RowEntry :=
  match p, a with
  | 3, 2 => some ⟨true, [(13, 1)], 0⟩
  | 3, 4 => some ⟨false, [(11, 2)], 11⟩
  | 5, 2 => some ⟨true, [(31, 1)], 0⟩
  | 5, 4 => some ⟨false, [(11, 1), (71, 1)], 11⟩
  | 7, 2 => some ⟨false, [(3, 1), (19, 1)], 3⟩
  | 7, 4 => some ⟨true, [(2801, 1)], 0⟩
  | 11, 2 => some ⟨false, [(7, 1), (19, 1)], 7⟩
  | 11, 4 => some ⟨false, [(5, 1)], 5⟩
  | 13, 2 => some ⟨false, [(3, 1), (61, 1)], 3⟩
  | 13, 4 => some ⟨true, [(30941, 1)], 0⟩
  | 17, 2 => some ⟨true, [(307, 1)], 0⟩
  | 17, 4 => some ⟨true, [(88741, 1)], 0⟩
  | 19, 2 => some ⟨false, [(3, 1), (127, 1)], 3⟩
  | 19, 4 => some ⟨false, [(151, 1)], 151⟩
  | 23, 2 => some ⟨false, [(7, 1), (79, 1)], 7⟩
  | 23, 4 => some ⟨true, [(292561, 1)], 0⟩
  | 29, 2 => some ⟨false, [(13, 1), (67, 1)], 13⟩
  | 29, 4 => some ⟨true, [(732541, 1)], 0⟩
  | 31, 2 => some ⟨false, [(3, 1), (331, 1)], 3⟩
  | 31, 4 => some ⟨false, [(5, 1), (11, 1)], 5⟩
  | 37, 2 => some ⟨false, [(3, 1), (7, 1), (67, 1)], 3⟩
  | 37, 4 => some ⟨false, [(11, 1), (41, 1)], 11⟩
  | 47, 2 => some ⟨false, [(37, 1), (61, 1)], 37⟩
  | 47, 4 => some ⟨false, [(11, 1), (31, 1)], 11⟩
  | 53, 2 => some ⟨false, [(7, 1), (409, 1)], 7⟩
  | 53, 4 => some ⟨false, [(11, 1), (131, 1)], 11⟩
  | 59, 2 => some ⟨true, [(3541, 1)], 0⟩
  | 59, 4 => some ⟨false, [(11, 1), (41, 1), (151, 1), (181, 1)], 11⟩
  | 61, 2 => some ⟨false, [(3, 1), (13, 1), (97, 1)], 3⟩
  | 61, 4 => some ⟨false, [(5, 1), (131, 1)], 5⟩
  | 67, 2 => some ⟨false, [(3, 1), (7, 2), (31, 1)], 3⟩
  | 67, 4 => some ⟨false, [], 761⟩
  | 71, 2 => some ⟨true, [(5113, 1)], 0⟩
  | 71, 4 => some ⟨false, [(5, 1), (11, 1), (211, 1)], 5⟩
  | 73, 2 => some ⟨false, [(3, 1)], 3⟩
  | 73, 4 => some ⟨true, [(28792661, 1)], 0⟩
  | 79, 2 => some ⟨false, [(3, 1), (7, 2), (43, 1)], 3⟩
  | 79, 4 => some ⟨true, [(39449441, 1)], 0⟩
  | 83, 2 => some ⟨false, [(19, 1), (367, 1)], 19⟩
  | 83, 4 => some ⟨true, [(48037081, 1)], 0⟩
  | 107, 2 => some ⟨false, [(7, 1), (13, 1), (127, 1)], 7⟩
  | 107, 4 => some ⟨false, [(211, 1)], 211⟩
  | 139, 2 => some ⟨false, [(3, 1), (13, 1), (499, 1)], 3⟩
  | 139, 4 => some ⟨false, [(41, 1)], 41⟩
  | 419, 2 => some ⟨false, [(13, 1)], 13⟩
  | 419, 4 => some ⟨false, [(31, 1)], 31⟩
  | _, _ => none

def qLookup24 (p : ℕ) : Option (List (ℕ × ℕ)) :=
  match p with
  | 5 => some [(3, 1)]
  | 13 => some [(7, 1)]
  | 17 => some [(3, 2)]
  | 37 => some [(19, 1)]
  | _ => none

def predFreeList24 : List ℕ := [3, 5, 7, 11, 17, 19, 23, 29, 37, 47, 53, 59, 61, 67, 71, 73, 79, 83, 107, 127, 139, 151, 419]
def oddPrimesList421 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

def table24 : Table24 := ⟨rowLookup24, qLookup24, predFreeList24, oddPrimesList421⟩

/-- Concrete 607-node refutation certificate for `B-SPLIT-24` (`b ≥ 4` on `{2, 4}`-OPNs). -/
def bsplit24Cert : Cert24 :=
  .brInOut 3 (.brRole 3 (some (.brInOut 5 (.brRole 5 (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brRole 13 (some (.leafLB)) (some (.leafLB)) (none) (none) (none))))) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brRole 13 (some (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.leafUB)))) (some (.brInOut 17 (.brRole 17 (some (.leafLB)) (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.leafLB) (.brInOut 53 (.leafLB) (.brInOut 59 (.leafLB) (.brInOut 61 (.leafLB) (.brInOut 67 (.leafLB) (.brInOut 71 (.leafLB) (.brInOut 73 (.leafLB) (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.brInOut 127 (.leafLB) (.brInOut 131 (.leafLB) (.brInOut 137 (.leafLB) (.brInOut 139 (.leafLB) (.brInOut 149 (.leafLB) (.brInOut 151 (.leafLB) (.brInOut 157 (.leafLB) (.brInOut 163 (.leafLB) (.brInOut 167 (.leafLB) (.brInOut 173 (.leafLB) (.brInOut 179 (.leafLB) (.brInOut 181 (.leafLB) (.brInOut 191 (.leafLB) (.brInOut 193 (.leafLB) (.brInOut 197 (.leafLB) (.brInOut 199 (.leafLB) (.brInOut 211 (.leafLB) (.brInOut 223 (.leafLB) (.brInOut 227 (.leafLB) (.brInOut 229 (.leafLB) (.brInOut 233 (.leafLB) (.brInOut 239 (.leafLB) (.brInOut 241 (.leafLB) (.brInOut 251 (.leafLB) (.brInOut 257 (.leafLB) (.brInOut 263 (.leafLB) (.brInOut 269 (.leafLB) (.brInOut 271 (.leafLB) (.brInOut 277 (.leafLB) (.brInOut 281 (.leafLB) (.brInOut 283 (.leafLB) (.brInOut 293 (.leafLB) (.brInOut 307 (.leafLB) (.brInOut 311 (.leafLB) (.brInOut 313 (.leafLB) (.brInOut 317 (.leafLB) (.brInOut 331 (.leafLB) (.brInOut 337 (.leafLB) (.brInOut 347 (.leafLB) (.brInOut 349 (.leafLB) (.brInOut 353 (.leafLB) (.brInOut 359 (.leafLB) (.brInOut 367 (.leafLB) (.brInOut 373 (.leafLB) (.brInOut 379 (.leafLB) (.brInOut 383 (.leafLB) (.brInOut 389 (.leafLB) (.brInOut 397 (.leafLB) (.brInOut 401 (.leafLB) (.brInOut 409 (.leafLB) (.brInOut 419 (.brRole 419 (some (.leafUB)) (none) (none) (none) (none)) (.leafUB)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.brInOut 23 (.brRole 23 (none) (some (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.leafLB) (.brInOut 53 (.leafLB) (.leafUB))))))))) (none) (none) (none)) (.brInOut 29 (.brRole 29 (some (.leafUB)) (some (.brInOut 31 (.leafLB) (.brInOut 37 (.brRole 37 (none) (none) (none) (none) (none)) (.leafUB)))) (none) (none) (none)) (.leafUB)))))) (none) (none) (none))))) (some (.brInOut 7 (.leafLB) (.brInOut 11 (.leafLB) (.brRole 13 (some (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.leafLB) (.brInOut 53 (.leafLB) (.brInOut 59 (.leafLB) (.brRole 61 (some (.leafCol 3)) (some (.leafLB)) (none) (none) (none)))))))))))))) (some (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.brRole 47 (none) (none) (none) (none) (none)) (.brInOut 53 (.brRole 53 (none) (none) (none) (none) (none)) (.brInOut 59 (.brRole 59 (some (.brInOut 61 (.leafLB) (.brInOut 67 (.leafLB) (.brInOut 71 (.leafLB) (.brInOut 73 (.leafLB) (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.brInOut 127 (.leafLB) (.brInOut 131 (.leafLB) (.brInOut 137 (.leafLB) (.brInOut 139 (.leafLB) (.brInOut 149 (.leafLB) (.brInOut 151 (.leafLB) (.brInOut 157 (.leafLB) (.brInOut 163 (.leafLB) (.brInOut 167 (.leafLB) (.brInOut 173 (.leafLB) (.brInOut 179 (.leafLB) (.brInOut 181 (.leafLB) (.brInOut 191 (.leafLB) (.brInOut 193 (.leafLB) (.brInOut 197 (.leafLB) (.brInOut 199 (.leafLB) (.leafUB))))))))))))))))))))))))))))))) (none) (none) (none) (none)) (.brInOut 61 (.brRole 61 (some (.leafLB)) (some (.leafLB)) (none) (none) (none)) (.brInOut 67 (.brRole 67 (none) (some (.brInOut 71 (.leafLB) (.brInOut 73 (.leafLB) (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.brInOut 127 (.leafLB) (.brInOut 131 (.leafLB) (.brInOut 137 (.leafLB) (.brInOut 139 (.brRole 139 (some (.leafLB)) (none) (none) (none) (none)) (.leafUB))))))))))))))))) (none) (none) (none)) (.brInOut 71 (.brRole 71 (some (.brInOut 73 (.leafLB) (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.brInOut 127 (.leafLB) (.leafUB))))))))))))) (none) (none) (none) (none)) (.brInOut 73 (.brRole 73 (some (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.leafUB))))))))))) (some (.brInOut 79 (.leafLB) (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.leafLB) (.brInOut 109 (.leafLB) (.brInOut 113 (.leafLB) (.leafUB))))))))))) (none) (none) (none)) (.brInOut 79 (.brRole 79 (none) (some (.brInOut 83 (.leafLB) (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.brInOut 101 (.leafLB) (.brInOut 103 (.leafLB) (.brInOut 107 (.brRole 107 (none) (some (.leafLB)) (none) (none) (none)) (.leafUB)))))))) (none) (none) (none)) (.brInOut 83 (.brRole 83 (none) (some (.brInOut 89 (.leafLB) (.brInOut 97 (.leafLB) (.leafUB)))) (none) (none) (none)) (.leafUB))))))))))))))))))) (none) (none) (none))))) (none)) (.brInOut 7 (.brRole 7 (some (.brInOut 11 (.leafLB) (.brRole 13 (some (.leafUB)) (some (.brInOut 17 (.leafLB) (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)))) (some (.brInOut 17 (.leafLB) (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)))) (some (.brInOut 17 (.leafLB) (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)))) (none)))) (some (.brInOut 11 (.brRole 11 (some (.leafLB)) (none) (none) (none) (none)) (.brRole 13 (some (.leafUB)) (some (.brInOut 17 (.brRole 17 (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.brRole 37 (some (.leafLB)) (none) (none) (none) (none)) (.leafUB))))))) (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.leafUB)))))) (none) (none) (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.brRole 31 (some (.leafCol 3)) (none) (none) (none) (none)) (.leafUB))))))) (.brInOut 19 (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))) (some (.brInOut 17 (.brRole 17 (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.brRole 31 (some (.leafLB)) (none) (none) (none) (none)) (.leafUB)))))) (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.brRole 29 (some (.leafCol 13)) (some (.leafUB)) (none) (none) (none)) (.leafUB))))) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))) (some (.brInOut 17 (.brRole 17 (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.leafUB))))))) (some (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.leafUB)))))) (none) (none) (none)) (.brInOut 19 (.brRole 19 (some (.leafUB)) (some (.leafUB)) (none) (none) (none)) (.leafUB)))) (none)))) (none) (none) (none)) (.leafUB)))) (some (.brInOut 5 (.brRole 5 (some (.leafLB)) (some (.leafLB)) (some (.brInOut 7 (.leafLB) (.brRole 11 (none) (some (.brInOut 13 (.leafLB) (.brInOut 17 (.leafLB) (.brInOut 19 (.leafLB) (.brInOut 23 (.leafLB) (.brInOut 29 (.leafLB) (.brInOut 31 (.leafLB) (.brInOut 37 (.leafLB) (.brInOut 41 (.leafLB) (.brInOut 43 (.leafLB) (.brInOut 47 (.leafLB) (.brInOut 53 (.leafLB) (.brInOut 59 (.leafLB) (.brInOut 61 (.leafLB) (.brInOut 67 (.leafLB) (.brInOut 71 (.leafLB) (.leafUB))))))))))))))))) (none) (none) (none)))) (some (.leafLB)) (none)) (.brInOut 7 (.brRole 7 (some (.leafLB)) (some (.brRole 11 (some (.leafLB)) (none) (none) (none) (none))) (none) (none) (none)) (.leafUB)))) (none) (none) (none)) (.leafUB)

set_option maxRecDepth 4096 in

theorem bsplit24_cert_valid : checkCert24 table24 initState24 bsplit24Cert = true := by
  decide

end OddPerfect.Paper.BSplit24Cert

end
