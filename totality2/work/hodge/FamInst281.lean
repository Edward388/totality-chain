/-
  hodge/FamInst281.lean — T41 (goal G865e): F′_281 is indecomposable. The data of the rank certificate
  hodge/FamCert281 (columns C = 279 units mod 3934, the first 279 elements xs of F′_281 and the last ℓ = 3921) and
  the finite checks of hodge/FamBridge.fam_counts, by rfl (tools/g865_inst.py):
    indec281   a list S over F′_281 balanced at every t ∈ C contains every element of xs exactly as often as ℓ,
  so a balanced subset of F′_281 is ∅ or F′_281. Lean 4 core.
-/
import hodge.FamCert281
import hodge.FamBridge
import hodge.RowEval

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace FamInst281
open MailletLin MailletBridge FamBridge

def xs : List Nat := [1, 15, 29, 43, 57, 71, 85, 99, 113, 127, 141, 155, 169, 183, 197, 211, 225, 239, 253, 267, 295, 309, 323, 337, 351, 365, 379, 393, 407, 421, 435, 449, 463, 477, 491, 505, 519, 533, 547, 561, 575, 589, 603, 617, 631, 645, 659, 673, 687, 701, 715, 729, 743, 757, 771, 785, 799, 813, 827, 841, 855, 869, 883, 897, 911, 925, 939, 953, 967, 981, 995, 1009, 1023, 1037, 1051, 1065, 1079, 1093, 1107, 1121, 1135, 1149, 1163, 1177, 1191, 1205, 1219, 1233, 1247, 1261, 1275, 1289, 1303, 1317, 1331, 1345, 1359, 1373, 1387, 1401, 1415, 1429, 1443, 1457, 1471, 1485, 1499, 1513, 1527, 1541, 1555, 1569, 1583, 1597, 1611, 1625, 1639, 1653, 1667, 1681, 1695, 1709, 1723, 1737, 1751, 1765, 1779, 1793, 1807, 1821, 1835, 1849, 1863, 1877, 1891, 1905, 1919, 1933, 1947, 1961, 1975, 1989, 2003, 2017, 2031, 2045, 2059, 2073, 2087, 2101, 2115, 2129, 2143, 2157, 2171, 2185, 2199, 2213, 2227, 2241, 2255, 2269, 2283, 2297, 2311, 2325, 2339, 2353, 2367, 2381, 2395, 2409, 2423, 2437, 2451, 2465, 2479, 2493, 2507, 2521, 2535, 2549, 2563, 2577, 2591, 2605, 2619, 2633, 2647, 2661, 2675, 2689, 2703, 2717, 2731, 2745, 2759, 2773, 2787, 2801, 2815, 2829, 2843, 2857, 2871, 2885, 2899, 2913, 2927, 2941, 2955, 2969, 2983, 2997, 3011, 3025, 3039, 3053, 3067, 3081, 3095, 3109, 3123, 3137, 3151, 3165, 3179, 3193, 3207, 3221, 3235, 3249, 3263, 3277, 3291, 3305, 3319, 3333, 3347, 3361, 3375, 3389, 3403, 3417, 3431, 3445, 3459, 3473, 3487, 3501, 3515, 3529, 3543, 3557, 3571, 3585, 3599, 3613, 3627, 3641, 3655, 3669, 3683, 3697, 3711, 3725, 3739, 3753, 3767, 3781, 3795, 3809, 3823, 3837, 3851, 3865, 3879, 3893, 3907]
def C : List Nat := [1, 3, 5, 9, 11, 13, 15, 17, 19, 23, 25, 27, 29, 31, 33, 37, 39, 41, 43, 45, 47, 51, 53, 55, 57, 59, 61, 65, 67, 69, 71, 73, 75, 79, 81, 83, 85, 87, 89, 93, 95, 97, 99, 101, 103, 107, 109, 111, 113, 115, 117, 121, 123, 125, 127, 129, 131, 135, 137, 139, 141, 143, 145, 149, 151, 153, 155, 157, 159, 163, 165, 167, 169, 171, 173, 177, 179, 181, 183, 185, 187, 191, 193, 195, 197, 199, 201, 205, 207, 209, 211, 213, 215, 219, 221, 223, 225, 227, 229, 233, 235, 237, 239, 241, 243, 247, 249, 251, 253, 255, 257, 261, 263, 265, 267, 269, 271, 275, 277, 279, 283, 285, 289, 291, 293, 295, 297, 299, 303, 305, 307, 309, 311, 313, 317, 319, 321, 323, 325, 327, 331, 333, 335, 337, 339, 341, 345, 347, 349, 351, 353, 355, 359, 361, 363, 365, 367, 369, 373, 375, 377, 379, 381, 383, 387, 389, 391, 393, 395, 397, 401, 403, 405, 407, 409, 411, 415, 417, 419, 421, 423, 425, 429, 431, 433, 435, 437, 439, 443, 445, 447, 449, 451, 453, 457, 459, 461, 463, 465, 467, 471, 473, 475, 477, 479, 481, 485, 487, 489, 491, 493, 495, 499, 501, 503, 505, 507, 509, 513, 515, 517, 519, 521, 523, 527, 529, 531, 533, 535, 537, 541, 543, 545, 547, 549, 551, 555, 557, 559, 561, 563, 565, 569, 571, 573, 575, 577, 579, 583, 585, 587, 589, 591, 593, 597, 599, 601, 603, 605, 607, 611, 613, 615, 617, 619, 621, 625, 627, 629, 631, 633, 635, 639, 641, 643, 645, 647, 649, 653]

theorem hA_def : FamCert281.A = C.map (fun t => rowA 3934 t xs) := rfl
theorem hcl_def : FamCert281.cl = C.map (fun t => 2 * (((t * 3921) % 3934 : Nat) : Int) - ((3934 : Nat) : Int)) := rfl
theorem hW_def : FamCert281.W = smul (-1519486829791473746638375430333401007379829020616954339761289687400193961229365868016002634670942218971877916155892211017964770454220372515652288) (ones 279) := rfl
theorem len_xs : xs.length = 279 := rfl

def neChk : Bool := xs.all (fun y => !(Nat.beq 3921 y))

theorem cnt_ok : RowEval.cntChk xs = true := rfl
theorem last0 : Nat.beq (cnt 3921 xs) 0 = true := rfl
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

/-- **F′_281 is indecomposable**: a list over F′_281 balanced at every t ∈ C has equal counts. -/
theorem indec281 (S : List Nat) (hS : ∀ y, y ∈ S → y ∈ xs ∨ y = 3921)
    (hbal : ∀ t, t ∈ C → tsum 3934 t S + tsum 3934 t S = S.length * 3934) :
    gv xs S = smul (cnt 3921 S : Int) (ones 279) := by
  have hA : allLen xs.length (C.map (fun t => rowA 3934 t xs)) = true := by
    rw [len_xs, ← hA_def]; exact FamCert281.allLen_A
  have hc : lcs xs.length FamCert281.B (C.map (fun t => rowA 3934 t xs)) = sid 1519486829791473746638375430333401007379829020616954339761289687400193961229365868016002634670942218971877916155892211017964770454220372515652288 xs.length := by
    rw [len_xs, ← hA_def]; exact FamCert281.cert
  have hW : mv FamCert281.B (C.map (fun t => 2 * (((t * 3921) % 3934 : Nat) : Int) - ((3934 : Nat) : Int)))
      = smul (-1519486829791473746638375430333401007379829020616954339761289687400193961229365868016002634670942218971877916155892211017964770454220372515652288) (ones xs.length) := by
    rw [len_xs, ← hcl_def, FamCert281.w_eq, hW_def]
  have hrow := RowEval.hrow_of 3934 xs C cnt_ok
  have hl := RowEval.hl_of 3934 3921 xs C last0
  have hne : ∀ y, y ∈ xs → 3921 ≠ y := fun y hy => ne_of_beq_false (all_mem _ xs y neChk_ok hy)
  have r := fam_counts 3934 3921 xs C 1519486829791473746638375430333401007379829020616954339761289687400193961229365868016002634670942218971877916155892211017964770454220372515652288 (fun h => nomatch h) FamCert281.B hA hc hW hrow hl hne S hS hbal
  rw [len_xs] at r
  exact r

end FamInst281

#print axioms FamInst281.hA_def
#print axioms FamInst281.hcl_def
#print axioms FamInst281.hW_def
#print axioms FamInst281.len_xs
#print axioms FamInst281.cnt_ok
#print axioms FamInst281.last0
#print axioms FamInst281.neChk_ok
#print axioms FamInst281.all_mem
#print axioms FamInst281.ne_of_beq_false
#print axioms FamInst281.indec281
