/-
  lib/acc/AccLEncT.lean — T46 shared library, P vs NP cell 4 (A3-EW), amplification: the L′ encoding with the truth
  table of G and the block count B (window 5 proposal, 2026-12-20 00:20 PST). bitGt is bitGb with the block count
  2^(t+1) given as B (bitGt_eq); chkLBt reads G only through its table tg, over |tg| positions, and chkLBt with
  B = 2^(t+1) and tg = tabA q G is chkLBb (chkLBt_eq); lprimeT_eq: the body of L′ with chkLBt is bitLB. preT is the
  new prefix natI t ++ natI N ++ natI B ++ tabI ta ++ tabI tm ++ natI i0 ++ natI i1 ++ itemP tg ++ natI K ++ listI A
  ++ itemP bs; for the field tables of F (N = |F|), advice of length ≤ N with entries ≤ N, and any jb,
  |preT … ++ jb| ≤ 2 (t + B + |tg| + K + |bs|) + |jb| + 22 (N+1)^3 (len_uT_poly).
    bitGt, chkLBt, preT, bitGt_eq, chkLBt_eq, lprimeT_eq, len_preT, len_uT_poly
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLEncPoly

namespace LibAccLEncT
open Found.Pnp815 LibAccEwAF2 LibAccEwSplit LibAccEwAvg LibAccHardExists LibAccHadAgree LibAccEwParity
open LibAccAdvice LibAccLChk LibAccEncGBit LibAccLBit LibAccLBitAdv LibAccChkLBb LibAccFieldTable LibKumTower
open LibAccLBridge LibAccLEnc LibAccLEncF LibAccEncW LibAccTabRestrict

def bitGt (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) : Bool :=
  walk B (fun r i => dotB (getW (cube (t + 1)) i) (binT (t + 1) (evI ta tm i0 r (cfIL i0 i1 z)))) 0 N i

def chkLBt (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs z : List Bool) : Bool :=
  match Nat.ble K (agrH (bitGt t N B ta tm i0 i1 z) (bitAt tg) 0 tg.length) with
  | true => agreeB A bs z
  | false => false

def preT (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs : List Bool) : List Bool :=
  natI t ++ natI N ++ natI B ++ tabI ta ++ tabI tm ++ natI i0 ++ natI i1 ++ itemP tg ++ natI K ++ listI A ++ itemP bs

theorem bitGt_eq (t N : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (z : List Bool) (i : Nat) :
    bitGt t N (2 ^ (t + 1)) ta tm i0 i1 z i = bitGb t N ta tm i0 i1 z i := rfl

theorem chkLBt_eq (t N : Nat) (ta tm : List (List Nat)) (i0 i1 q : Nat) (G : AF) (K : Nat) (A : List Nat)
    (bs z : List Bool) :
    chkLBt t N (2 ^ (t + 1)) ta tm i0 i1 (tabA q G) K A bs z = chkLBb t N ta tm i0 i1 q G K A bs z := by
  have ha : agrH (bitGt t N (2 ^ (t + 1)) ta tm i0 i1 z) (bitAt (tabA q G)) 0 (tabA q G).length =
      agrH (bitGb t N ta tm i0 i1 z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q) := by
    rw [len_tabA]
    exact agrH_congr _ _ _ _ (2 ^ q) 0 (fun _ _ => rfl)
      (fun j hj => bitAt_tabA q G j (by rw [Nat.zero_add] at hj; exact hj))
  unfold chkLBt chkLBb
  rw [ha]
  cases Nat.ble K (agrH (bitGb t N ta tm i0 i1 z) (fun i => evA (asgB (getW (cube q) i)) G) 0 (2 ^ q)) with
  | true => rfl
  | false => rfl

section
variable {R : Type} (F : FFData R)

/-- **The body of L′ with the table of G is the bit language.** -/
theorem lprimeT_eq (t q m : Nat) (G : AF) (K : Nat) (A : List Nat) (bs : List Bool) (j : Nat) (hj : j < 2 ^ m) :
    anySP (fun z => chkLBt t F.els.length (2 ^ (t + 1)) (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length)
        (enc F F.K.zero) (enc F F.K.one) (tabA q G) K A bs z && bitAt z (valM (getW (cube m) j))) (allBitsP (2 ^ m)) =
      bitLB F t q G K A bs (2 ^ m) j := by
  rw [← lprime_eq F t q m G K A bs j hj]
  rw [allBitsP_cube, anySP_anyL, anySP_anyL]
  exact anyL_congr _ _ (cube (2 ^ m)) (fun z => by rw [chkLBt_eq])

theorem len_preT (t N B : Nat) (ta tm : List (List Nat)) (i0 i1 : Nat) (tg : List Bool) (K : Nat) (A : List Nat)
    (bs : List Bool)
    (hta : ta.length ≤ N) (hra : ∀ r, r ∈ ta → r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N)
    (htm : tm.length ≤ N) (hrm : ∀ r, r ∈ tm → r.length ≤ N ∧ ∀ a, a ∈ r → a ≤ N)
    (h0 : i0 ≤ N) (h1 : i1 ≤ N) (hA : A.length ≤ N) (hAe : ∀ a, a ∈ A → a ≤ N) :
    (preT t N B ta tm i0 i1 tg K A bs).length ≤
      (2 * t + 2) + (2 * N + 2) + 2 * ((N + 1) * ((N + 1) * (2 * N + 2))) + 2 * (2 * N + 2) + (2 * B + 2) +
        (2 * tg.length + 2) + (2 * K + 2) + (N + 1) * (2 * N + 2) + (2 * bs.length + 2) := by
  unfold preT
  simp only [len_app, len_natI, len_itemP]
  have ha := len_tabI N N (Nat.le_refl N) ta hta hra
  have hm := len_tabI N N (Nat.le_refl N) tm htm hrm
  have hl := Nat.le_trans (len_listI N A hA hAe) (Nat.mul_le_mul (Nat.succ_le_succ hA) (Nat.le_refl (2 * N + 2)))
  have hi0 : 2 * i0 + 2 ≤ 2 * N + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h0) 2
  have hi1 : 2 * i1 + 2 ≤ 2 * N + 2 := Nat.add_le_add_right (Nat.mul_le_mul (Nat.le_refl 2) h1) 2
  generalize (tabI ta).length = a at ha ⊢
  generalize (tabI tm).length = b at hm ⊢
  generalize (listI A).length = c at hl ⊢
  generalize (N + 1) * ((N + 1) * (2 * N + 2)) = X at ha hm ⊢
  generalize (N + 1) * (2 * N + 2) = Y at hl ⊢
  have e : 2 * X = X + X := by lib_nat
  have e2 : 2 * (2 * N + 2) = (2 * N + 2) + (2 * N + 2) := by lib_nat
  rw [e, e2]
  generalize 2 * i0 + 2 = v0 at hi0 ⊢; generalize 2 * i1 + 2 = v1 at hi1 ⊢
  generalize 2 * t + 2 = u1; generalize 2 * N + 2 = u2 at hi0 hi1 ⊢; generalize 2 * B + 2 = u3
  generalize 2 * tg.length + 2 = u4; generalize 2 * K + 2 = u5; generalize 2 * bs.length + 2 = u6
  have e3 : u1 + u2 + u3 + a + b + v0 + v1 + u4 + u5 + c + u6 = (u1 + u2 + u3 + u4 + u5 + u6) + ((a + b) + (v0 + v1) + c) := by
    lib_nat
  have e4 : u1 + u2 + (X + X) + (u2 + u2) + u3 + u4 + u5 + Y + u6 = (u1 + u2 + u3 + u4 + u5 + u6) + ((X + X) + (u2 + u2) + Y) := by
    lib_nat
  rw [e3, e4]
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha hm) (Nat.add_le_add hi0 hi1)) hl) _

/-- **Polynomial length of the new L′ input.** -/
theorem len_uT_poly (t B : Nat) (tg : List Bool) (K : Nat) (A : List Nat) (bs jb : List Bool)
    (hA : A.length ≤ F.els.length) (hAe : ∀ a, a ∈ A → a ≤ F.els.length) :
    (preT t F.els.length B (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero) (enc F F.K.one)
      tg K A bs ++ jb).length ≤
      2 * (t + B + tg.length + K + bs.length) + jb.length +
        22 * ((F.els.length + 1) * (F.els.length + 1) * (F.els.length + 1)) := by
  rw [len_app]
  have h := len_preT t F.els.length B (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
    (enc F F.K.one) tg K A bs
    (Nat.le_of_eq (len_tabL _ _)) (tab_ok _ _ (fun i j => Nat.le_of_lt (addI_lt F i j)))
    (Nat.le_of_eq (len_tabL _ _)) (tab_ok _ _ (fun i j => Nat.le_of_lt (mulI_lt F i j)))
    (Nat.le_of_lt (enc_lt F F.K.zero)) (Nat.le_of_lt (enc_lt F F.K.one)) hA hAe
  generalize (preT t F.els.length B (tabL (addI F) F.els.length) (tabL (mulI F) F.els.length) (enc F F.K.zero)
    (enc F F.K.one) tg K A bs).length = P at h ⊢
  generalize F.els.length = N at h ⊢
  generalize tg.length = G at h ⊢
  generalize bs.length = Bs at h ⊢
  generalize jb.length = J
  have e : 2 * (t + B + G + K + Bs) + J + 22 * ((N + 1) * (N + 1) * (N + 1)) =
      ((2 * t + 2) + (2 * N + 2) + 2 * ((N + 1) * ((N + 1) * (2 * N + 2))) + 2 * (2 * N + 2) + (2 * B + 2) +
        (2 * G + 2) + (2 * K + 2) + (N + 1) * (2 * N + 2) + (2 * Bs + 2)) + J + (18 * (N * N * N) + 52 * (N * N) + 44 * N) := by
    lib_nat
  rw [e]
  exact Nat.le_trans (Nat.add_le_add_right h J) (Nat.le_add_right _ _)

end

end LibAccLEncT

#print axioms LibAccLEncT.bitGt_eq
#print axioms LibAccLEncT.chkLBt_eq
#print axioms LibAccLEncT.lprimeT_eq
#print axioms LibAccLEncT.len_preT
#print axioms LibAccLEncT.len_uT_poly
