/-
  lang/ModN — T49 (O3') (iii): **congruence modulo N = Σ σ^i in ℤ[C_ℓ]** in coefficient form:
  u ≡ v (mod N) :⟺ ∃ t, u(b) = v(b) + t for every b.
    modn_refl, modn_symm, modn_trans
    modn_mul    u ≡ u' ⇒ u·v ≡ u'·v                 (the shift Σ_a v(b − a) = Σ v is independent of b)
  Lean 4 core only, proofs by hand (lib_int), no axioms.
-/
import lang.GroupRing
import lib.IntRing
import lib.RingTac

namespace ModN

open FTAChain ZMod YMChain FiniteRecChain DetChain GroupRing

variable (m : Nat)

def ModN (u v : V Int (m + 1)) : Prop := ∃ t : Int, ∀ b, gt LibInt.intR m u b = gt LibInt.intR m v b + t

theorem modn_refl (u : V Int (m + 1)) : ModN m u u := ⟨0, fun b => by lib_int⟩

theorem modn_symm (u v : V Int (m + 1)) (h : ModN m u v) : ModN m v u := by
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, fun b => by rw [ht b]; lib_int⟩

theorem modn_trans (u v w : V Int (m + 1)) (h1 : ModN m u v) (h2 : ModN m v w) : ModN m u w := by
  obtain ⟨t, ht⟩ := h1
  obtain ⟨s, hs⟩ := h2
  exact ⟨s + t, fun b => by rw [ht b, hs b]; lib_int⟩

theorem sum_split (f g : Zp m → Int) (t : Int) : ∀ l : List (Zp m),
    sumK LibInt.intR (fun a => (f a + t) * g a) l
      = sumK LibInt.intR (fun a => f a * g a) l + t * sumK LibInt.intR g l
  | [] => by show (0 : Int) = 0 + t * 0; lib_int
  | a :: l => by
    show (f a + t) * g a + sumK LibInt.intR (fun a => (f a + t) * g a) l
      = (f a * g a + sumK LibInt.intR (fun a => f a * g a) l) + t * (g a + sumK LibInt.intR g l)
    rw [sum_split f g t l]
    generalize sumK LibInt.intR (fun a => f a * g a) l = X
    generalize sumK LibInt.intR g l = Y
    lib_int

/-- **u ≡ u' (mod N) ⇒ u v ≡ u' v (mod N)**. -/
theorem modn_mul (u u' v : V Int (m + 1)) (h : ModN m u u') :
    ModN m (gmul LibInt.intR m u v) (gmul LibInt.intR m u' v) := by
  obtain ⟨t, ht⟩ := h
  refine ⟨t * sumK LibInt.intR (gt LibInt.intR m v) (L m), fun b => ?_⟩
  rw [gt_mul, gt_mul]
  have e1 : sumK LibInt.intR (fun a => LibInt.intR.mul (gt LibInt.intR m u a)
        (gt LibInt.intR m v ((ring m).add b ((ring m).neg a)))) (L m)
      = sumK LibInt.intR (fun a => (gt LibInt.intR m u' a + t) * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))) (L m) :=
    sumK_ext LibInt.intR _ _ (fun a => by
      show gt LibInt.intR m u a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))
        = (gt LibInt.intR m u' a + t) * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))
      rw [ht a]) (L m)
  rw [e1, sum_split]
  have e2 : sumK LibInt.intR (fun a => gt LibInt.intR m v ((ring m).add b ((ring m).neg a))) (L m)
      = sumK LibInt.intR (gt LibInt.intR m v) (L m) := by
    have hinv : ∀ a, (ring m).add b ((ring m).neg ((ring m).add b ((ring m).neg a))) = a := fun a => by lib_ring
    exact reindex LibInt.intR (L m) (CMInert.complete_allZ m LibInt.intR)
      (fun a => (ring m).add b ((ring m).neg a)) (fun a => (ring m).add b ((ring m).neg a)) hinv hinv
      (gt LibInt.intR m v)
  rw [e2]
  show sumK LibInt.intR (fun a => gt LibInt.intR m u' a * gt LibInt.intR m v ((ring m).add b ((ring m).neg a))) (L m)
      + t * sumK LibInt.intR (gt LibInt.intR m v) (L m)
    = sumK LibInt.intR (fun a => LibInt.intR.mul (gt LibInt.intR m u' a) (gt LibInt.intR m v ((ring m).add b ((ring m).neg a)))) (L m)
      + t * sumK LibInt.intR (gt LibInt.intR m v) (L m)
  rfl

end ModN

#print axioms ModN.modn_refl
#print axioms ModN.modn_symm
#print axioms ModN.modn_trans
#print axioms ModN.sum_split
#print axioms ModN.modn_mul
