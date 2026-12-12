/-
  lang/CycGal — T49 (general ℓ, Galois action on the group ring): for c, d ∈ 𝔽_ℓ with c·d = 1,
    σ_c(u)(b) = u(b·d),   so σ_c(σ^a) = σ^(ac)   (on ℤ[ζ_ℓ]: ζ ↦ ζ^c).
    scale_sum    Σ_x F(x·d) = Σ_x F(x)          (x ↦ xd is a permutation)
    gt_gsig, gsig_mono, gsig_add, gsig_mul, gsig_one, gsig_zero      σ_c is a ring map R[C_ℓ] → R[C_ℓ]
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GroupRingFrob
import lib.RingTac

namespace CycGal

open FTAChain ZMod YMChain FiniteRecChain DetChain Frobenius GroupRing GroupRingFrob

variable {R : Type} (K : CRing R) (m : Nat) (c d : Zp m) (hcd : (ring m).mul c d = (ring m).one)

include hcd in
theorem scale_sum (F : Zp m → R) : sumK K (fun x => F ((ring m).mul x d)) (L m) = sumK K F (L m) :=
  reindex K _ (CMInert.complete_allZ m K) (fun x => (ring m).mul x d) (fun y => (ring m).mul y c)
    (fun x => by
      show (ring m).mul ((ring m).mul x d) c = x
      calc (ring m).mul ((ring m).mul x d) c = (ring m).mul x ((ring m).mul c d) := by lib_ring
        _ = (ring m).mul x (ring m).one := by rw [hcd]
        _ = x := by lib_ring)
    (fun y => by
      show (ring m).mul ((ring m).mul y c) d = y
      calc (ring m).mul ((ring m).mul y c) d = (ring m).mul y ((ring m).mul c d) := by lib_ring
        _ = (ring m).mul y (ring m).one := by rw [hcd]
        _ = y := by lib_ring) F

/-- σ_c(u)(b) = u(b·d). -/
def gsig (u : V R (m + 1)) : V R (m + 1) := tb m (fun b => gt K m u ((ring m).mul b d))

theorem gt_gsig (u : V R (m + 1)) (b : Zp m) : gt K m (gsig K m d u) b = gt K m u ((ring m).mul b d) := gt_tb K m _ b

include hcd in
/-- b·d = a ⇔ b = a·c, as δ-values. -/
theorem delta_scale (a b : Zp m) : delta K ((ring m).mul b d) a = delta K b ((ring m).mul a c) := by
  unfold delta
  by_cases h : b = (ring m).mul a c
  · have h' : (ring m).mul b d = a := by
      rw [h]
      calc (ring m).mul ((ring m).mul a c) d = (ring m).mul a ((ring m).mul c d) := by lib_ring
        _ = (ring m).mul a (ring m).one := by rw [hcd]
        _ = a := by lib_ring
    rw [ite_pos' _ _ h, ite_pos' _ _ h']
  · have h' : ¬ (ring m).mul b d = a := fun e => h (by
      rw [← e]
      calc b = (ring m).mul b (ring m).one := by lib_ring
        _ = (ring m).mul b ((ring m).mul c d) := by rw [hcd]
        _ = (ring m).mul ((ring m).mul b d) c := by lib_ring)
    rw [ite_neg' _ _ h, ite_neg' _ _ h']

include hcd in
/-- **σ_c(σ^a) = σ^(ac)**. -/
theorem gsig_mono (a : Zp m) (s : R) : gsig K m d (mono K m a s) = mono K m ((ring m).mul a c) s :=
  ext K m _ _ (fun b => by rw [gt_gsig, gt_mono, gt_mono, delta_scale K m c d hcd])

theorem gsig_add (u v : V R (m + 1)) : gsig K m d (gadd K m u v) = gadd K m (gsig K m d u) (gsig K m d v) :=
  ext K m _ _ (fun b => by
    unfold gadd
    rw [gt_gsig, gt_tb, gt_tb, gt_gsig, gt_gsig])

include hcd in
theorem gsig_mul (u v : V R (m + 1)) : gsig K m d (gmul K m u v) = gmul K m (gsig K m d u) (gsig K m d v) :=
  ext K m _ _ (fun b => by
    rw [gt_gsig, gt_mul, gt_mul]
    have e : sumK K (fun a => K.mul (gt K m (gsig K m d u) a) (gt K m (gsig K m d v) ((ring m).add b ((ring m).neg a)))) (L m) =
        sumK K (fun a => K.mul (gt K m u ((ring m).mul a d)) (gt K m v ((ring m).add ((ring m).mul b d) ((ring m).neg ((ring m).mul a d))))) (L m) :=
      sumK_ext K _ _ (fun a => by
        rw [gt_gsig, gt_gsig]
        show K.mul (gt K m u ((ring m).mul a d)) (gt K m v ((ring m).mul ((ring m).add b ((ring m).neg a)) d)) = _
        rw [show (ring m).mul ((ring m).add b ((ring m).neg a)) d = (ring m).add ((ring m).mul b d) ((ring m).neg ((ring m).mul a d)) by lib_ring]) (L m)
    rw [e]
    exact (scale_sum K m c d hcd (fun x => K.mul (gt K m u x) (gt K m v ((ring m).add ((ring m).mul b d) ((ring m).neg x))))).symm)

theorem gsig_zero : gsig K m d (gzero K m) = gzero K m :=
  ext K m _ _ (fun b => by unfold gzero; rw [gt_gsig, gt_tb, gt_tb])

include hcd in
theorem gsig_one : gsig K m d (gone K m) = gone K m := by
  have e := gsig_mono K m c d hcd (ring m).zero K.one
  rw [show (ring m).mul (ring m).zero c = (ring m).zero by lib_ring] at e
  rw [show gone K m = mono K m (ring m).zero K.one from mono_pow K m (ring m).one K.one 0]
  exact e

end CycGal

#print axioms CycGal.scale_sum
#print axioms CycGal.gt_gsig
#print axioms CycGal.delta_scale
#print axioms CycGal.gsig_mono
#print axioms CycGal.gsig_add
#print axioms CycGal.gsig_mul
#print axioms CycGal.gsig_zero
#print axioms CycGal.gsig_one
