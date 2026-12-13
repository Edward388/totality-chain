/-
  lib/TlatTrAL.lean — T46 shared library: the trace Tr from Gamma_0(N p) to Gamma_0(N) (lib/TlatTrace2) commutes
  with an Atkin–Lehner matrix W_Q, N = Q M, p prime with N u − p v = 1. W = WQ Q M a b (p c0) d is an Atkin–Lehner
  matrix of level N and of level N p at once. W Rep_i = Rep'_i W with Rep'_i ∈ Gamma_0(N) (lib/TlatAL.al_move);
  the relation "p | cross(bot Rep'_i, bot Rep_k)" pairs each i with exactly one k (lib/TlatTrace2.count), and a
  duality with the adjoint W* (W* W = Q I) pairs each k with exactly one i, as in lib/TlatALTn.
    abs_dual          W* W = Q I, W A = A' W, W* B = B* W*, W* g = g* W*, A' = g B ⇒ A = g* B*
    cross_left        A = H B, det B = 1 ⇒ cross(bot A, bot B) = H_10
    move, rp_g0       W Rep_i = Rep'_i W, Rep'_i ∈ Gamma_0(N)
    dual, rel_eq      the relation for W at (i, k) equals the relation for W* at (k, i)
    tr_al             Tr (f ∘ W) = (Tr f) ∘ W for Gamma_0(N p)-invariant f
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.TlatTrace2
import lib.TlatALTn

namespace LibTlatTrAL
open DetChain LibRing LibHamSplit LibHamSL2 LibSL2Elem LibSL2Z LibSum LibSemi LibLegSum LibRelSum LibHeckeLattice
  LibGamma0 LibTlatAL LibTlatALTn LibTlatTrace2

/-- **Abstract duality** for W* W = Q I. -/
theorem abs_dual (Q : Nat) (hQ : 0 < Q) (W Ws A A' B Bs g gs : M2 Int) (hWW : mmul Z Ws W = sQ Q)
    (hA : mmul Z W A = mmul Z A' W) (hB : mmul Z Ws B = mmul Z Bs Ws) (hg : mmul Z Ws g = mmul Z gs Ws)
    (e : A' = mmul Z g B) : A = mmul Z gs Bs := by
  apply sq_cancel Q hQ
  calc mmul Z A (sQ Q) = mmul Z (sQ Q) A := (sq_comm Q A).symm
    _ = mmul Z (mmul Z Ws W) A := by rw [hWW]
    _ = mmul Z Ws (mmul Z A' W) := by rw [mmul_assoc, hA]
    _ = mmul Z (mmul Z Ws g) (mmul Z B W) := by rw [e, mmul_assoc Z g B W, mmul_assoc Z Ws g (mmul Z B W)]
    _ = mmul Z gs (mmul Z (mmul Z Ws B) W) := by rw [hg, mmul_assoc Z gs Ws (mmul Z B W), mmul_assoc Z Ws B W]
    _ = mmul Z gs (mmul Z Bs (mmul Z Ws W)) := by rw [hB, mmul_assoc Z Bs Ws W]
    _ = mmul Z (mmul Z gs Bs) (sQ Q) := by rw [hWW, mmul_assoc Z gs Bs (sQ Q)]

/-- cross(bot (H B), bot B) = H_10 when det B = 1. -/
theorem cross_left : ∀ H B : M2 Int, det2 Z B = Z.one → cross (bot (mmul Z H B)) (bot B) = H.m10
  | ⟨h0, h1, h2, h3⟩, ⟨b0, b1, b2, b3⟩, hd => by
    have hd' : Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2)) = Z.one := hd
    show Z.add (Z.mul (Z.add (Z.mul h2 b0) (Z.mul h3 b2)) b3) (Z.neg (Z.mul (Z.add (Z.mul h2 b1) (Z.mul h3 b3)) b2)) = h2
    calc _ = Z.mul h2 (Z.add (Z.mul b0 b3) (Z.neg (Z.mul b1 b2))) := by lib_ring
      _ = h2 := by rw [hd']; lib_ring

section
variable (q Q : Nat) (M u : Int)

def Pz : Int := ((q + 2 : Nat) : Int)
def Nz : Int := Z.mul (Q : Int) M

/-- The lower-left parameter of Rep_i: Rep_i.m10 = N · rc i. -/
def rc : Nat → Int
  | 0 => Z.zero
  | _ + 1 => u

/-- W in its level-N form. -/
def WN (a b c0 d : Int) : M2 Int := WQ (Q : Int) M a b (Z.mul (Pz q) c0) d

/-- Rep'_i = W Rep_i adj(W) / Q. -/
def Rp (a b c0 d : Int) (i : Nat) : M2 Int :=
  gq (Q : Int) M a b (Z.mul (Pz q) c0) d (Rep (Z.mul (Nz Q M) u) i).m00 (Rep (Z.mul (Nz Q M) u) i).m01 (rc u i)
    (Rep (Z.mul (Nz Q M) u) i).m11

def rW (a b c0 d : Int) (i k : Nat) : Bool :=
  LibIntDvdB.idvB (q + 2) (cross (bot (Rp q Q M u a b c0 d i)) (bot (Rep (Z.mul (Nz Q M) u) k)))

def cond (a b c0 d : Int) : Prop := sub Z (Z.mul (Z.mul (Q : Int) a) d) (Z.mul (Z.mul b M) (Z.mul (Pz q) c0)) = Z.one

theorem rep_form : ∀ i, Rep (Z.mul (Nz Q M) u) i
    = (⟨(Rep (Z.mul (Nz Q M) u) i).m00, (Rep (Z.mul (Nz Q M) u) i).m01, Z.mul (Z.mul (Q : Int) M) (rc u i),
        (Rep (Z.mul (Nz Q M) u) i).m11⟩ : M2 Int)
  | 0 => by
    apply m2_ext
    · rfl
    · rfl
    · show Z.zero = Z.mul (Z.mul (Q : Int) M) Z.zero; lib_ring
    · rfl
  | _ + 1 => rfl

theorem move (a b c0 d : Int) (h : cond q Q M a b c0 d) (i : Nat) :
    mmul Z (WN q Q M a b c0 d) (Rep (Z.mul (Nz Q M) u) i) = mmul Z (Rp q Q M u a b c0 d i) (WN q Q M a b c0 d) := by
  have e := al_move (Q : Int) M a b (Z.mul (Pz q) c0) d (Rep (Z.mul (Nz Q M) u) i).m00 (Rep (Z.mul (Nz Q M) u) i).m01
    (rc u i) (Rep (Z.mul (Nz Q M) u) i).m11 h
  rw [← rep_form Q M u i] at e
  exact e

theorem rp_g0 (a b c0 d : Int) (h : cond q Q M a b c0 d) (i : Nat) : G0 Z (Nz Q M) (Rp q Q M u a b c0 d i) := by
  have hr := rep_g0 (Nz Q M) u i
  rw [rep_form Q M u i] at hr
  exact al_g0 (Q : Int) M a b (Z.mul (Pz q) c0) d _ _ _ _ h hr

theorem cond_dual (a b c0 d : Int) (h : cond q Q M a b c0 d) : cond q Q M d (Z.neg b) (Z.neg c0) a := by
  show sub Z (Z.mul (Z.mul (Q : Int) d) a) (Z.mul (Z.mul (Z.neg b) M) (Z.mul (Pz q) (Z.neg c0))) = Z.one
  rw [← h]; unfold sub; lib_ring

theorem ws_w (a b c0 d : Int) (h : cond q Q M a b c0 d) :
    mmul Z (WN q Q M d (Z.neg b) (Z.neg c0) a) (WN q Q M a b c0 d) = sQ Q := by
  have e := wd_wm Q M a b (Z.mul (Pz q) c0) d h
  rw [show Wm Q M d (Z.neg b) (Z.neg (Z.mul (Pz q) c0)) a = WN q Q M d (Z.neg b) (Z.neg c0) a by
    apply m2_ext <;> (dsimp only [Wm, WN, WQ] <;> lib_ring)] at e
  exact e

/-- W at level N p. -/
theorem wn_np (a b c0 d : Int) : WN q Q M a b c0 d = WQ (Q : Int) (Z.mul M (Pz q)) a b c0 d := by
  apply m2_ext <;> (dsimp only [WN, WQ] <;> lib_ring)

/-- **Duality**: the relation for W at (i, k) gives the relation for W* at (k, i). -/
theorem dual (hQ : 0 < Q) (v : Int) (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (i k : Nat) (hr : rW q Q M u a b c0 d i k = true) :
    rW q Q M u d (Z.neg b) (Z.neg c0) a k i = true := by
  have hd := cond_dual q Q M a b c0 d h
  have hG := rel_g0 (Nz Q M) (Pz q) u v h1 (rp_g0 q Q M u a b c0 d h i) (rep_g0 (Nz Q M) u k)
    (LibIntDvdB.idvB_sound _ _ hr)
  have e : Rp q Q M u a b c0 d i
      = mmul Z (mmul Z (Rp q Q M u a b c0 d i) (adj2 Z (Rep (Z.mul (Nz Q M) u) k))) (Rep (Z.mul (Nz Q M) u) k) :=
    (adj_cancel _ _ (det_rep _ k)).symm
  generalize hGd : mmul Z (Rp q Q M u a b c0 d i) (adj2 Z (Rep (Z.mul (Nz Q M) u) k)) = G at hG e
  obtain ⟨g0, g1, g2, g3⟩ := G
  obtain ⟨t, ht⟩ := hG.2
  have hG' : G0 Z (Z.mul (Q : Int) (Z.mul M (Pz q))) (⟨g0, g1, Z.mul (Z.mul (Q : Int) (Z.mul M (Pz q))) t, g3⟩ : M2 Int) := by
    have e2 : (⟨g0, g1, g2, g3⟩ : M2 Int) = ⟨g0, g1, Z.mul (Z.mul (Q : Int) (Z.mul M (Pz q))) t, g3⟩ := by
      apply m2_ext
      · rfl
      · rfl
      · show g2 = _; rw [show g2 = Z.mul (Z.mul (Nz Q M) (Pz q)) t from ht]; simp only [Nz]; lib_ring
      · rfl
    rw [← e2]
    exact ⟨hG.1, ⟨t, by rw [show g2 = Z.mul (Z.mul (Nz Q M) (Pz q)) t from ht]; simp only [Nz]; lib_ring⟩⟩
  have hdNp : sub Z (Z.mul (Z.mul (Q : Int) d) a) (Z.mul (Z.mul (Z.neg b) (Z.mul M (Pz q))) (Z.neg c0)) = Z.one := by
    rw [← hd]; unfold sub; lib_ring
  have hgmove := al_move (Q : Int) (Z.mul M (Pz q)) d (Z.neg b) (Z.neg c0) a g0 g1 t g3 hdNp
  have hgs := al_g0 (Q : Int) (Z.mul M (Pz q)) d (Z.neg b) (Z.neg c0) a g0 g1 t g3 hdNp hG'
  have eg : (⟨g0, g1, g2, g3⟩ : M2 Int) = ⟨g0, g1, Z.mul (Z.mul (Q : Int) (Z.mul M (Pz q))) t, g3⟩ := by
    apply m2_ext
    · rfl
    · rfl
    · show g2 = _; rw [show g2 = Z.mul (Z.mul (Nz Q M) (Pz q)) t from ht]; simp only [Nz]; lib_ring
    · rfl
  rw [eg] at e
  rw [← wn_np] at hgmove
  have hA := abs_dual Q hQ (WN q Q M a b c0 d) (WN q Q M d (Z.neg b) (Z.neg c0) a) (Rep (Z.mul (Nz Q M) u) i)
    (Rp q Q M u a b c0 d i) (Rep (Z.mul (Nz Q M) u) k) (Rp q Q M u d (Z.neg b) (Z.neg c0) a k) _ _
    (ws_w q Q M a b c0 d h) (move q Q M u a b c0 d h i) (move q Q M u d (Z.neg b) (Z.neg c0) a hd k) hgmove e
  generalize gq (Q : Int) (Z.mul M (Pz q)) d (Z.neg b) (Z.neg c0) a g0 g1 t g3 = gs at hA hgs
  have hB : Rp q Q M u d (Z.neg b) (Z.neg c0) a k = mmul Z (adj2 Z gs) (Rep (Z.mul (Nz Q M) u) i) := by
    rw [hA, ← mmul_assoc, LibGamma0Coset.adj_mul_self Z gs hgs.1, id_mul]
  show LibIntDvdB.idvB (q + 2) (cross (bot (Rp q Q M u d (Z.neg b) (Z.neg c0) a k)) (bot (Rep (Z.mul (Nz Q M) u) i))) = true
  rw [hB, cross_left _ _ (det_rep _ i)]
  obtain ⟨s, hs⟩ := hgs.2
  refine LibIntDvdB.idvB_complete _ (Nat.zero_lt_succ _) _ ⟨Z.neg (Z.mul (Z.mul (Q : Int) M) s), ?_⟩
  show Z.neg gs.m10 = _
  rw [hs]; show _ = Z.mul (Pz q) _; lib_ring

theorem rel_eq (hQ : 0 < Q) (v : Int) (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (i k : Nat) :
    rW q Q M u a b c0 d i k = rW q Q M u d (Z.neg b) (Z.neg c0) a k i := by
  cases h2 : rW q Q M u a b c0 d i k with
  | true => exact (dual q Q M u hQ v h1 a b c0 d h i k h2).symm
  | false =>
    cases h3 : rW q Q M u d (Z.neg b) (Z.neg c0) a k i with
    | false => rfl
    | true =>
      have := dual q Q M u hQ v h1 d (Z.neg b) (Z.neg c0) a (cond_dual q Q M a b c0 d h) k i h3
      rw [nn, nn, h2] at this
      exact Bool.noConfusion this
end

section
variable {V : Type} (K : CRing V)

theorem count_rp (q Q : Nat) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (M u v : Int)
    (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (i : Nat) :
    sum (toSemi K) (fun k => indK (toSemi K) (rW q Q M u a b c0 d i k)) (rng (q + 3)) = K.one :=
  count K q hP (Nz Q M) u v h1 _ _ (Rp q Q M u a b c0 d i).m00 (Rp q Q M u a b c0 d i).m01
    (by have hd' : Z.add (Z.mul (Rp q Q M u a b c0 d i).m00 (Rp q Q M u a b c0 d i).m11)
          (Z.neg (Z.mul (Rp q Q M u a b c0 d i).m01 (Rp q Q M u a b c0 d i).m10)) = Z.one := (rp_g0 q Q M u a b c0 d h i).1
        exact hd')

/-- **The trace commutes with W_Q** on Gamma_0(N p)-invariant f (N = Q M, p prime, N u − p v = 1). -/
theorem tr_al (q Q : Nat) (hQ : 0 < Q) (hP : ∀ d, d ∣ q + 2 → d = 1 ∨ d = q + 2) (M u v : Int)
    (h1 : Z.add (Z.mul (Nz Q M) u) (Z.neg (Z.mul (Pz q) v)) = Z.one)
    (a b c0 d : Int) (h : cond q Q M a b c0 d) (f : V × V → V)
    (hf : ∀ γ, G0 Z (Z.mul (Nz Q M) (Pz q)) γ → ∀ ω, f (actC K γ ω) = f ω) (ω : V × V) :
    Tr2 K q (Z.mul (Nz Q M) u) (fun w => f (actC K (WN q Q M a b c0 d) w)) ω
      = Tr2 K q (Z.mul (Nz Q M) u) f (actC K (WN q Q M a b c0 d) ω) := by
  unfold Tr2
  rw [sum_ext (toSemi K) _ (fun i => f (actC K (Rp q Q M u a b c0 d i) (actC K (WN q Q M a b c0 d) ω))) (fun i => by
    show f (actC K (WN q Q M a b c0 d) (actC K (Rep (Z.mul (Nz Q M) u) i) ω)) = _
    rw [← actC_mul, ← actC_mul, move q Q M u a b c0 d h i])]
  refine rel_sum (toSemi K) (rW q Q M u a b c0 d) (rng (q + 3)) (rng (q + 3)) _ _
    (fun i _ => count_rp K q Q hP M u v h1 a b c0 d h i) (fun k _ => ?_) (fun i k hr => ?_)
  · rw [sum_ext (toSemi K) _ _ (fun i => by rw [rel_eq q Q M u hQ v h1 a b c0 d h i k])]
    exact count_rp K q Q hP M u v h1 d (Z.neg b) (Z.neg c0) a (cond_dual q Q M a b c0 d h) k
  · have hM := rel_g0 (Nz Q M) (Pz q) u v h1 (rp_g0 q Q M u a b c0 d h i) (rep_g0 (Nz Q M) u k)
      (LibIntDvdB.idvB_sound _ _ hr)
    show f (actC K (Rp q Q M u a b c0 d i) (actC K (WN q Q M a b c0 d) ω))
      = f (actC K (Rep (Z.mul (Nz Q M) u) k) (actC K (WN q Q M a b c0 d) ω))
    rw [← adj_cancel (Rp q Q M u a b c0 d i) (Rep (Z.mul (Nz Q M) u) k) (det_rep _ k), actC_mul, hf _ hM]
end

end LibTlatTrAL

#print axioms LibTlatTrAL.abs_dual
#print axioms LibTlatTrAL.cross_left
#print axioms LibTlatTrAL.rep_form
#print axioms LibTlatTrAL.move
#print axioms LibTlatTrAL.rp_g0
#print axioms LibTlatTrAL.cond_dual
#print axioms LibTlatTrAL.ws_w
#print axioms LibTlatTrAL.wn_np
#print axioms LibTlatTrAL.dual
#print axioms LibTlatTrAL.rel_eq
#print axioms LibTlatTrAL.count_rp
#print axioms LibTlatTrAL.tr_al
