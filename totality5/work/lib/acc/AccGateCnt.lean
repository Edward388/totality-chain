/-
  lib/acc/AccGateCnt.lean — T46 shared library (P vs NP cell 5' round 1717, the gate-count normalization asked for by
  window 5 (GateNorm)). Applying LibAccLayNorm to every layer from the input side (normT) gives a circuit with the same
  output values (normT_val), the same depth and last layer (normT_len, normT_last), no more wires (normT_wC), whose
  gate count is at most the wires plus the depth plus the last layer size (normT_gC); gates stay in any class closed
  under shifting the sum (normT_gok). Hence a width-5 circuit with D layers and W wires gives one with at most
  W + D + 25 gates (gate_norm), in particular for ACC gates of modulus M > 0 (gate_norm_acc).
    nAL, nBL, normT, normT_val, normT_ok, normT_last, normT_len, normT_wC, normT_gC, normT_gok, gate_norm, gate_norm_acc
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccLayNorm
import lib.acc.AccCompGt

namespace LibAccGateCnt
set_option autoImplicit false
open LibAccDepGen (Lay)
open LibAccW5Par (okC lastK strip wl)
open LibAccW5Split (len wC)
open LibAccW5SplitG (layG upG gok CompG upG_congr AccG)
open LibAccCompGt (gC CompGt)
open LibAccNcEnum (nth nth_lt)
open LibAccLayNorm (sel cK wE cB layer_norm wl_nA wl_nB cK_le cK_pos)

/-- the renumbered layer. -/
def nAL (R : Nat) (w h : Nat → Nat → Nat) (K : Nat) : Lay :=
  (R, fun j s => w (nth (sel R w K) j) s, fun j s => h (nth (sel R w K) j) s)

/-- the next layer reading the kept gates only. -/
def nBL (R : Nat) (w h : Nat → Nat → Nat) (K R2 : Nat) (w2 h2 : Nat → Nat → Nat) : Lay :=
  (cK R w K, fun i j => wE R2 w2 i (nth (sel R w K) j), fun i s => h2 i (s + cB R w h K R2 w2 i))

/-- normalize all layers, the first being a. -/
def normT : Lay × Nat → List (Lay × Nat) → List (Lay × Nat)
  | a, [] => [a]
  | ((R, w, h), K), ((R2, w2, h2), K2) :: L => (nAL R w h K, cK R w K) :: normT (nBL R w h K R2 w2 h2, K2) L

theorem normT_ok : ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), okC Kp (a :: L) → okC Kp (normT a L)
  | [], _, _, h => h
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), Kp, hok =>
    ⟨hok.1, hok.2.1, normT_ok L (nBL R w h K R2 w2 h2, K2) (cK R w K)
      ⟨cK_pos R w K hok.2.2.1, Nat.le_refl _, hok.2.2.2.2⟩⟩

theorem normT_val : ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), okC Kp (a :: L) →
    ∀ v i, upG (strip (normT a L)) v i = upG (strip (a :: L)) v i
  | [], _, _, _, _, _ => rfl
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), Kp, hok, v, i => by
    show upG (strip (normT (nBL R w h K R2 w2 h2, K2) L))
        (layG R (fun j s => w (nth (sel R w K) j) s) (fun j s => h (nth (sel R w K) j) s) v) i =
      upG (strip L) (layG R2 w2 h2 (layG R w h v)) i
    rw [normT_val L (nBL R w h K R2 w2 h2, K2) (cK R w K) ⟨cK_pos R w K hok.2.2.1, Nat.le_refl _, hok.2.2.2.2⟩]
    exact upG_congr (strip L) _ _ (fun t => layer_norm R w h K R2 w2 h2 hok.2.2.2.1 v t) i

theorem normT_last : ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), lastK Kp (normT a L) = lastK Kp (a :: L)
  | [], _, _ => rfl
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), _ =>
    normT_last L (nBL R w h K R2 w2 h2, K2) (cK R w K)

theorem normT_len : ∀ (L : List (Lay × Nat)) (a : Lay × Nat), len (normT a L) = len (a :: L)
  | [], _ => rfl
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K) => by
    show len (normT (nBL R w h K R2 w2 h2, K2) L) + 1 = len L + 1 + 1
    rw [normT_len L (nBL R w h K R2 w2 h2, K2)]; rfl

theorem normT_wC : ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), okC Kp (a :: L) →
    wC (normT a L) ≤ wC (a :: L)
  | [], _, _, _ => Nat.le_refl _
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), Kp, hok => by
    show wl (cK R w K) (nAL R w h K) + wC (normT (nBL R w h K R2 w2 h2, K2) L) ≤
      wl K (R, w, h) + (wl K2 (R2, w2, h2) + wC L)
    have i1 := normT_wC L (nBL R w h K R2 w2 h2, K2) (cK R w K) ⟨cK_pos R w K hok.2.2.1, Nat.le_refl _, hok.2.2.2.2⟩
    have i2 : wC ((nBL R w h K R2 w2 h2, K2) :: L) ≤ wl K2 (R2, w2, h2) + wC L :=
      Nat.add_le_add_right (wl_nB R w h K R2 w2 h2 K2 hok.2.2.2.1) _
    exact Nat.add_le_add (wl_nA R w h K) (Nat.le_trans i1 i2)

theorem normT_gC : ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), okC Kp (a :: L) →
    gC (normT a L) ≤ wC (a :: L) + len L + lastK Kp (a :: L)
  | [], ((R, w, h), K), _, _ => by
    show K + 0 ≤ wl K (R, w, h) + 0 + 0 + K
    exact Nat.le_add_left K _
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), Kp, hok => by
    show cK R w K + gC (normT (nBL R w h K R2 w2 h2, K2) L) ≤
      wl K (R, w, h) + (wl K2 (R2, w2, h2) + wC L) + (len L + 1) + lastK K2 L
    have i1 := normT_gC L (nBL R w h K R2 w2 h2, K2) (cK R w K) ⟨cK_pos R w K hok.2.2.1, Nat.le_refl _, hok.2.2.2.2⟩
    have i2 : wC ((nBL R w h K R2 w2 h2, K2) :: L) ≤ wl K2 (R2, w2, h2) + wC L :=
      Nat.add_le_add_right (wl_nB R w h K R2 w2 h2 K2 hok.2.2.2.1) _
    have i3 : gC (normT (nBL R w h K R2 w2 h2, K2) L) ≤ wl K2 (R2, w2, h2) + wC L + len L + lastK K2 L :=
      Nat.le_trans i1 (Nat.add_le_add_right (Nat.add_le_add_right i2 _) _)
    have i4 := Nat.add_le_add (cK_le R w K) i3
    refine Nat.le_trans i4 (Nat.le_of_eq ?_)
    show LibAccDep2Sep.gsum (fun t => LibAccLayNorm.rowW R w t) K + 1 + (wl K2 (R2, w2, h2) + wC L + len L + lastK K2 L) =
      LibAccDep2Sep.gsum (fun t => LibAccLayNorm.rowW R w t) K + (wl K2 (R2, w2, h2) + wC L) + (len L + 1) + lastK K2 L
    generalize wl K2 (R2, w2, h2) = b
    generalize wC L = c
    generalize len L = d
    generalize lastK K2 L = e
    generalize LibAccDep2Sep.gsum (fun t => LibAccLayNorm.rowW R w t) K = a
    lib_nat

theorem normT_gok (G : (Nat → Nat) → Prop) (hG : ∀ (f : Nat → Nat) (c : Nat), G f → G (fun s => f (s + c))) :
    ∀ (L : List (Lay × Nat)) (a : Lay × Nat) (Kp : Nat), okC Kp (a :: L) → gok G (a :: L) → gok G (normT a L)
  | [], _, _, _, hg => hg
  | ((R2, w2, h2), K2) :: L, ((R, w, h), K), Kp, hok, hg =>
    ⟨fun j hj => hg.1 _ (nth_lt _ K j hj),
     normT_gok G hG L (nBL R w h K R2 w2 h2, K2) (cK R w K) ⟨cK_pos R w K hok.2.2.1, Nat.le_refl _, hok.2.2.2.2⟩
      ⟨fun i hi => hG _ _ (hg.2.1 i hi), hg.2.2⟩⟩

/-- **gate normalization**: wires and depth bound the gate count. -/
theorem gate_norm (G : (Nat → Nat) → Prop) (hG : ∀ (f : Nat → Nat) (c : Nat), G f → G (fun s => f (s + c)))
    (n D W : Nat) (hC : CompG G n D W) : CompGt G n D (W + D + 25) :=
  match hC with
  | ⟨[], h1, h2, h3, _, h5, h6⟩ => ⟨[], h1, h2, h3, Nat.zero_le _, h5, h6⟩
  | ⟨a :: L, h1, h2, h3, h4, h5, h6⟩ =>
    ⟨normT a L, normT_ok L a _ h1, (normT_last L a _).trans h2, (normT_len L a).symm ▸ h3,
      Nat.le_trans (normT_gC L a _ h1) (by
        rw [h2]
        exact Nat.add_le_add_right (Nat.add_le_add h4 (Nat.le_trans (Nat.le_succ _) h3)) 25),
      normT_gok G hG L a _ h1 h5,
      fun x c d hc hd => (normT_val L a _ h1 _ _).trans (h6 x c d hc hd)⟩

theorem gate_norm_acc (M : Nat) (hM : 0 < M) (n D W : Nat) (hC : CompG (AccG M) n D W) :
    CompGt (AccG M) n D (W + D + 25) :=
  gate_norm (AccG M) (fun f c hf => LibAccW5Sub.accG_shift M hM f c hf) n D W hC

end LibAccGateCnt

#print axioms LibAccGateCnt.normT_ok
#print axioms LibAccGateCnt.normT_val
#print axioms LibAccGateCnt.normT_last
#print axioms LibAccGateCnt.normT_len
#print axioms LibAccGateCnt.normT_wC
#print axioms LibAccGateCnt.normT_gC
#print axioms LibAccGateCnt.normT_gok
#print axioms LibAccGateCnt.gate_norm
#print axioms LibAccGateCnt.gate_norm_acc
