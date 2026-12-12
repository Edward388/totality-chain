/-
  hodge/FamInst239.lean — T41 (goal G865e): F′_239 is indecomposable. The data of the rank certificate
  hodge/FamCert239 (columns C = 237 units mod 3346, the first 237 elements xs of F′_239 and the last ℓ = 3333) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec239   a list S over F′_239 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_239 is ∅ or F′_239. Lean 4 core.
-/
import hodge.FamCert239
import hodge.FamBridge
import hodge.RowEval

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst239
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 29, 43, 57, 71, 85, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225, 253, 267, 281, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449, 463, 477, 491, 505, 519, 533, 547, 561, 575, 589, 603, 617, 631, 645, 659, 673, 687, 701, 715, 729, 743, 757, 771, 785, 799, 813, 827, 841, 855, 869, 883, 897, 911, 925, 939, 953, 967, 981, 995, 1009, 1023, 1037, 1051, 1065, 1079, 1093, 1107, 1121, 1135, 1149, 1163, 1177, 1191, 1205, 1219, 1233, 1247, 1261, 1275, 1289, 1303, 1317, 1331, 1345, 1359, 1373, 1387, 1401, 1415, 1429, 1443, 1457, 1471, 1485, 1499, 1513, 1527, 1541, 1555, 1569, 1583, 1597, 1611, 1625, 1639, 1653, 1667, 1681, 1695, 1709, 1723, 1737, 1751, 1765, 1779, 1793, 1807, 1821, 1835, 1849, 1863, 1877, 1891, 1905, 1919, 1933, 1947, 1961, 1975, 1989, 2003, 2017, 2031, 2045, 2059, 2073, 2087, 2101, 2115, 2129, 2143, 2157, 2171, 2185, 2199, 2213, 2227, 2241, 2255, 2269, 2283, 2297, 2311, 2325, 2339, 2353, 2367, 2381, 2395, 2409, 2423, 2437, 2451, 2465, 2479, 2493, 2507, 2521, 2535, 2549, 2563, 2577, 2591, 2605, 2619, 2633, 2647, 2661, 2675, 2689, 2703, 2717, 2731, 2745, 2759, 2773, 2787, 2801, 2815, 2829, 2843, 2857, 2871, 2885, 2899, 2913, 2927, 2941, 2955, 2969, 2983, 2997, 3011, 3025, 3039, 3053, 3067, 3081, 3095, 3109, 3123, 3137, 3151, 3165, 3179, 3193, 3207, 3221, 3235, 3249, 3263, 3277, 3291, 3305, 3319]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97, 99, 101, 103, 107, 109, 111, 113, 115, 117, 121, 123, 125, 127, 129, 131, 135, 137, 139, 141, 143, 145, 149, 151, 153, 155, 157, 159, 163, 165, 167, 169, 171, 173, 177, 179, 181, 183, 185, 187, 191, 193, 195, 197, 199, 201, 205, 207, 209, 211, 213, 215, 219, 221, 223, 225, 227, 229, 233, 235, 237, 241, 243, 247, 249, 251, 253, 255, 257, 261, 263, 265, 267, 269, 271, 275, 277, 279, 281, 283, 285, 289, 291, 293, 295, 297, 299, 303, 305, 307, 309, 311, 313, 317, 319, 321, 323, 325, 327, 331, 333, 335, 337, 339, 341, 345, 347, 349, 351, 353, 355, 359, 361, 363, 365, 367, 369, 373, 375, 377, 379, 381, 383, 387, 389, 391, 393, 395, 397, 401, 403, 405, 407, 409, 411, 415, 417, 419, 421, 423, 425, 429, 431, 433, 435, 437, 439, 443, 445, 447, 449, 451, 453, 457, 459, 461, 463, 465, 467, 471, 473, 475, 477, 479, 481, 485, 487, 489, 491, 493, 495, 499, 501, 503, 505, 507, 509, 513, 515, 517, 519, 521, 523, 527, 529, 531, 533, 535, 537, 541, 543, 545, 547, 549, 551, 555]

theorem hA_def : FamCert239.A = C.map (fun t => rowA 3346 t xs) := rfl
theorem hcl_def : FamCert239.cl = C.map (fun t => 2 * (((t * 3333) % 3346 : Nat) : Int) - ((3346 : Nat) : Int)) := rfl
theorem hW_def : FamCert239.W = smul (-56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508) (ones 237) := rfl
theorem len_xs : xs.length = 237 := rfl

def neChk : Bool := xs.all (fun y => !(Nat.beq 3333 y))

theorem cnt_ok : RowEval.cntChk xs = true := rfl
theorem last0 : Nat.beq (cnt 3333 xs) 0 = true := rfl
theorem neChk_ok : neChk = true := rfl

theorem all_mem {α : Type} (P : α → Bool) : ∀ (l : List α) (x : α), l.all P = true → x ∈ l → P x = true
  | [], _, _, h => nomatch h
  | y :: l, x, h, hx => by
    have h1 : P y = true := MailletBridge.and_true_left h
    have h2 : l.all P = true := MailletBridge.and_true_right h
    cases hx with
    | head => exact h1
    | tail _ hx' => exact all_mem P l x h2 hx'

theorem ne_of_beq_false {a b : Nat} (h : (!(Nat.beq a b)) = true) : a ≠ b := by
  intro e
  rw [e, beq_refl] at h
  exact nomatch h

/-- **F′_239 is indecomposable**: a list over F′_239 balanced at every t ∈ C has equal counts. -/
theorem indec239 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 3333)
    (hbal : ∀ t, t ∈ C → tsum 3346 t S + tsum 3346 t S = S.length * 3346) :
    gv xs S = smul (cnt 3333 S : Int) (ones 237) := by
  have hA : allLen xs.length (C.map (fun t => rowA 3346 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert239.allLen_A
  have hc : lcs xs.length FamCert239.B (C.map (fun t => rowA 3346 t xs)) = sid 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert239.cert
  have hW : mv FamCert239.B (C.map (fun t => 2 * (((t * 3333) % 3346 : Nat) : Int) - ((3346 : Nat) : Int)))
      = smul (-56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert239.w_eq, hW_def]
  have hrow := RowEval.hrow_of 3346 xs C cnt_ok
  have hl := RowEval.hl_of 3346 3333 xs C last0
  have hne : ∀ y, y ∈ xs → 3333 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 3346 3333 xs C 56157907904031471304330678884247234412313036877933085770763692290086701956957570549636574204098753898107908389703508 (fun h => nomatch h) FamCert239.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst239

#print axioms FamInst239.hA_def
#print axioms FamInst239.hcl_def
#print axioms FamInst239.hW_def
#print axioms FamInst239.len_xs
#print axioms FamInst239.cnt_ok
#print axioms FamInst239.last0
#print axioms FamInst239.neChk_ok
#print axioms FamInst239.all_mem
#print axioms FamInst239.ne_of_beq_false
#print axioms FamInst239.indec239
