/-
  lang/GEval — T54, cycle 828 (step 3): **evaluation of the group ring K[C_(m+1)] at an (m+1)-th root of unity is a ring map**:
    gev z u = Σ_a u(a) z^a       (z^(m+1) = 1)
    pw_md       z^(n mod (m+1)) = z^n
    pw_val_add  z^((a + b).val) = z^a z^b
    gev_add, gev_mul, gev_mono
  With K = ℤ/p², z = the Teichmüller root of order ℓ, and ℤ[C_ℓ] → (ℤ/p²)[C_ℓ] coefficientwise, this is the map ι₂ of StickVal.
  Lean 4 core only, proofs by hand (lib_ring), no axioms.
-/
import lang.GroupRingFrob
import lang.HasseCM
import lib.RingTac
import lib.Semi

namespace GEval

open FTAChain ZMod YMChain Frobenius GroupRing GroupRingFrob

variable {R : Type} (K : DetChain.CRing R) (m : Nat)

def gev (z : R) (u : V R (m + 1)) : R := sumK K (fun a => K.mul (gt K m u a) (pw K z a.val)) (L m)

theorem pw_mulq (z : R) (hz : pw K z (m + 1) = K.one) (r : Nat) : ∀ q : Nat, pw K z (r + q * (m + 1)) = pw K z r
  | 0 => by rw [Nat.zero_mul, Nat.add_zero]
  | q + 1 => by
    rw [show r + (q + 1) * (m + 1) = (r + q * (m + 1)) + (m + 1) by lib_nat, HasseCM.pw_add' K z _ (m + 1), hz, pw_mulq z hz r q]
    lib_ring

theorem pw_md (z : R) (hz : pw K z (m + 1) = K.one) (n : Nat) : pw K z (md m n) = pw K z n := by
  obtain ⟨q, hq⟩ := md_spec m n
  calc pw K z (md m n) = pw K z (md m n + q * (m + 1)) := (pw_mulq K m z hz (md m n) q).symm
    _ = pw K z n := by rw [← hq]

theorem pw_val_add (z : R) (hz : pw K z (m + 1) = K.one) (a b : Zp m) :
    pw K z ((ring m).add a b).val = K.mul (pw K z a.val) (pw K z b.val) := by
  show pw K z (md m (a.val + b.val)) = _
  rw [pw_md K m z hz, HasseCM.pw_add']

/-- **gev is multiplicative.** -/
theorem gev_mul (z : R) (hz : pw K z (m + 1) = K.one) (u v : V R (m + 1)) :
    gev K m z (gmul K m u v) = K.mul (gev K m z u) (gev K m z v) := by
  unfold gev
  have h1 : ∀ c : Zp m, K.mul (gt K m (gmul K m u v) c) (pw K z c.val) =
      sumK K (fun a => K.mul (gt K m u a) (K.mul (gt K m v ((ring m).add c ((ring m).neg a))) (pw K z c.val))) (L m) := fun c => by
    rw [gt_mul, sumK_mul]
    exact sumK_ext K _ _ (fun a => by lib_ring) _
  rw [sumK_ext K _ _ h1, sumK_swap, sumK_mul]
  apply sumK_ext
  intro a
  rw [← mul_sumK]
  have h2 : sumK K (fun c => K.mul (gt K m v ((ring m).add c ((ring m).neg a))) (pw K z c.val)) (L m) =
      K.mul (sumK K (fun b => K.mul (gt K m v b) (pw K z b.val)) (L m)) (pw K z a.val) := by
    rw [← shift K m (fun c => K.mul (gt K m v ((ring m).add c ((ring m).neg a))) (pw K z c.val)) a, sumK_mul]
    apply sumK_ext
    intro b
    show K.mul (gt K m v ((ring m).add ((ring m).add b a) ((ring m).neg a))) (pw K z ((ring m).add b a).val) = _
    rw [show (ring m).add ((ring m).add b a) ((ring m).neg a) = b by lib_ring, pw_val_add K m z hz]
    lib_ring
  rw [h2]
  lib_ring

theorem gev_add (z : R) (u v : V R (m + 1)) : gev K m z (gadd K m u v) = K.add (gev K m z u) (gev K m z v) := by
  unfold gev
  rw [← sumK_add]
  apply sumK_ext
  intro a
  unfold gadd
  rw [gt_tb]
  lib_ring

theorem map_sumK {S A : Type} (Ks : DetChain.CRing S) (f : R → S) (hadd : ∀ a b, f (K.add a b) = Ks.add (f a) (f b))
    (hzero : f K.zero = Ks.zero) (g : A → R) : ∀ l : List A, f (sumK K g l) = sumK Ks (fun a => f (g a)) l
  | [] => hzero
  | a :: l => by
    show f (K.add (g a) (sumK K g l)) = Ks.add (f (g a)) (sumK Ks (fun a => f (g a)) l)
    rw [hadd, map_sumK Ks f hadd hzero g l]

/-- **change of coefficients** along a ring map f : R → S, coefficientwise. -/
def gmap {S : Type} (f : R → S) (u : V R (m + 1)) : V S (m + 1) := tb m (fun a => f (gt K m u a))

theorem gmap_mul {S : Type} (Ks : DetChain.CRing S) (f : R → S) (hadd : ∀ a b, f (K.add a b) = Ks.add (f a) (f b))
    (hmul : ∀ a b, f (K.mul a b) = Ks.mul (f a) (f b)) (hzero : f K.zero = Ks.zero) (u v : V R (m + 1)) :
    gmap K m f (gmul K m u v) = gmul Ks m (gmap K m f u) (gmap K m f v) := ext Ks m _ _ (fun c => by
  unfold gmap
  rw [gt_tb, gt_mul, gt_mul, map_sumK K Ks f hadd hzero]
  apply sumK_ext
  intro a
  rw [hmul, gt_tb, gt_tb])

theorem gmap_add {S : Type} (Ks : DetChain.CRing S) (f : R → S) (hadd : ∀ a b, f (K.add a b) = Ks.add (f a) (f b))
    (u v : V R (m + 1)) : gmap K m f (gadd K m u v) = gadd Ks m (gmap K m f u) (gmap K m f v) := ext Ks m _ _ (fun c => by
  unfold gmap gadd
  repeat rw [gt_tb]
  exact hadd _ _)

end GEval

#print axioms GEval.pw_mulq
#print axioms GEval.pw_md
#print axioms GEval.pw_val_add
#print axioms GEval.gev_mul
#print axioms GEval.map_sumK
#print axioms GEval.gev_add
#print axioms GEval.gmap_mul
#print axioms GEval.gmap_add
