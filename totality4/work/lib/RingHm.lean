/-
  lib/RingHm.lean — T46 shared library: ring homomorphisms and evaluation of polynomials along a homomorphism.
    Hm K L            homomorphisms of commutative rings (+, ·, 0, 1)
    hm_neg, hm_castN, hm_pw, hm_ghost     they respect negatives, p·1, powers and ghost components of Witt vectors
    evH φ v           the homomorphism K[X] → L with c ↦ φ(c), X ↦ v   (polynomial ring of lib/PolyCRing)
    evH_C, evH_X      its values on constants and on X
    hm_ext            two homomorphisms from K[X] that agree on constants and on X are equal
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.PtFrob
import lib.GhostInt

namespace LibRingHm
open DetChain LibRing LibSum LibPoly LibPolyNorm LibPolyEv LibPolyCRing LibGhostInt

/-- A homomorphism of commutative rings. -/
structure Hm {R S : Type} (K : CRing R) (L : CRing S) where
  f : R → S
  add : ∀ a b, f (K.add a b) = L.add (f a) (f b)
  mul : ∀ a b, f (K.mul a b) = L.mul (f a) (f b)
  one : f K.one = L.one
  zero : f K.zero = L.zero

section Gen
variable {R S : Type} {K : CRing R} {L : CRing S} (φ : Hm K L)

theorem hm_neg (a : R) : φ.f (K.neg a) = L.neg (φ.f a) := by
  have h : L.add (φ.f a) (φ.f (K.neg a)) = L.zero := by rw [← φ.add, K.add_neg, φ.zero]
  have e : φ.f (K.neg a) = L.add (L.neg (φ.f a)) (L.add (φ.f a) (φ.f (K.neg a))) := by lib_ring
  rw [e, h]; lib_ring

theorem hm_castN : ∀ m, φ.f (castN K m) = castN L m
  | 0 => φ.zero
  | m + 1 => by
    show φ.f (K.add K.one (castN K m)) = L.add L.one (castN L m)
    rw [φ.add, φ.one, hm_castN m]

theorem hm_pw (a : R) : ∀ n, φ.f (pw K a n) = pw L (φ.f a) n
  | 0 => φ.one
  | n + 1 => by
    show φ.f (K.mul (pw K a n) a) = L.mul (pw L (φ.f a) n) (φ.f a)
    rw [φ.mul, hm_pw a n]

theorem hm_sum_rng (g : Nat → R) : ∀ n, φ.f (sum (toSemi K) g (rng n)) = sum (toSemi L) (fun i => φ.f (g i)) (rng n)
  | 0 => φ.zero
  | n + 1 => by
    rw [sum_rng_succ, sum_rng_succ]
    show φ.f (K.add _ _) = L.add _ _
    rw [φ.add, hm_sum_rng g n]

theorem hm_ghost (k : Nat) (x : Nat → R) (n : Nat) : φ.f (ghost K k x n) = ghost L k (fun i => φ.f (x i)) n := by
  unfold ghost
  rw [hm_sum_rng]
  exact sum_rng_ext L _ _ (n + 1) (fun i _ => by
    show φ.f (K.mul _ _) = _
    rw [φ.mul, hm_pw, hm_pw, hm_castN])

def hcomp {T : Type} {M : CRing T} (ψ : Hm L M) (φ : Hm K L) : Hm K M where
  f a := ψ.f (φ.f a)
  add a b := by rw [φ.add, ψ.add]
  mul a b := by rw [φ.mul, ψ.mul]
  one := by rw [φ.one, ψ.one]
  zero := by rw [φ.zero, ψ.zero]

def hid (K : CRing R) : Hm K K := ⟨fun a => a, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩

/-! ## Evaluation on lists -/

/-- Σ φ(c_i) v^i. -/
def el (v : S) : List R → S
  | [] => L.zero
  | c :: l => L.add (φ.f c) (L.mul v (el v l))

theorem el_add (v : S) : ∀ a b : List R, el φ v (addP K a b) = L.add (el φ v a) (el φ v b)
  | [], b => (L.zero_add _).symm
  | c :: a, [] => by show _ = L.add _ L.zero; show el φ v (c :: a) = _; lib_ring
  | c :: a, d :: b => by
    show L.add (φ.f (K.add c d)) (L.mul v (el φ v (addP K a b))) = L.add (L.add (φ.f c) (L.mul v (el φ v a))) (L.add (φ.f d) (L.mul v (el φ v b)))
    rw [φ.add, el_add v a b]; lib_ring

theorem el_mulC (v : S) (c : R) : ∀ a : List R, el φ v (mulC K c a) = L.mul (φ.f c) (el φ v a)
  | [] => by show L.zero = L.mul (φ.f c) L.zero; lib_ring
  | d :: a => by
    show L.add (φ.f (K.mul c d)) (L.mul v (el φ v (mulC K c a))) = L.mul (φ.f c) (L.add (φ.f d) (L.mul v (el φ v a)))
    rw [φ.mul, el_mulC v c a]; lib_ring

theorem el_mul (v : S) : ∀ a b : List R, el φ v (mulP K a b) = L.mul (el φ v a) (el φ v b)
  | [], b => by show L.zero = L.mul L.zero (el φ v b); lib_ring
  | c :: a, b => by
    show el φ v (addP K (mulC K c b) (K.zero :: mulP K a b)) = L.mul (L.add (φ.f c) (L.mul v (el φ v a))) (el φ v b)
    rw [el_add, el_mulC]
    show L.add _ (L.add (φ.f K.zero) (L.mul v (el φ v (mulP K a b)))) = _
    rw [φ.zero, el_mul v a b]; lib_ring

end Gen

section Pol
variable {R S : Type} [DecidableEq R] {K : CRing R} {L : CRing S} (φ : Hm K L)

theorem el_trim (v : S) : ∀ l : List R, el φ v (trim K l) = el φ v l
  | [] => rfl
  | c :: l => by
    have ih := el_trim v l
    show _ = L.add (φ.f c) (L.mul v (el φ v l))
    rw [← ih]
    cases h : trim K l with
    | cons t ts => rw [trim_cons_cons K c t l ts h]; rfl
    | nil =>
      rw [trim_cons_nil K c l h]
      cases decEq c K.zero with
      | isFalse _ => rfl
      | isTrue h0 =>
        show L.zero = L.add (φ.f c) (L.mul v L.zero)
        rw [h0, φ.zero]; lib_ring

theorem el_emb (v : S) (l : List R) : el φ v (emb K l).1 = el φ v l := el_trim φ v l

/-- **Evaluation** K[X] → L along φ at v. -/
def evH (v : S) : Hm (polyR K) L where
  f p := el φ v p.1
  add a b := by show el φ v (emb K _).1 = _; rw [el_emb, el_add]
  mul a b := by show el φ v (emb K _).1 = _; rw [el_emb, el_mul]
  one := by
    show el φ v (emb K [K.one]).1 = _
    rw [el_emb]; show L.add (φ.f K.one) (L.mul v L.zero) = L.one
    rw [φ.one]; lib_ring
  zero := rfl

theorem evH_C (v : S) (c : R) : (evH φ v).f (Cp K c) = φ.f c := by
  show el φ v (emb K [c]).1 = _
  rw [el_emb]; show L.add (φ.f c) (L.mul v L.zero) = φ.f c; lib_ring

theorem evH_X (v : S) : (evH φ v).f (Xp K) = v := by
  show el φ v (emb K [K.zero, K.one]).1 = _
  rw [el_emb]; show L.add (φ.f K.zero) (L.mul v (L.add (φ.f K.one) (L.mul v L.zero))) = v
  rw [φ.zero, φ.one]; lib_ring

/-- The constants K → K[X]. -/
def cH (K : CRing R) : Hm K (polyR K) :=
  ⟨Cp K, LibPtPow.Cp_add K, fun a b => (LibPtChebDemo.Cp_mul K a b).symm, rfl, LibPtPow.Cp_zero K⟩

theorem hm_ext_list (α β : Hm (polyR K) L) (hc : ∀ c, α.f (Cp K c) = β.f (Cp K c)) (hx : α.f (Xp K) = β.f (Xp K)) :
    ∀ l : List R, α.f (emb K l) = β.f (emb K l)
  | [] => α.zero.trans β.zero.symm
  | c :: l => by rw [LibPtFactor.emb_cons, α.add, β.add, α.mul, β.mul, hc, hx, hm_ext_list α β hc hx l]

/-- **Homomorphisms from K[X] are determined by constants and X.** -/
theorem hm_ext (α β : Hm (polyR K) L) (hc : ∀ c, α.f (Cp K c) = β.f (Cp K c)) (hx : α.f (Xp K) = β.f (Xp K)) (p : Pt K) :
    α.f p = β.f p := by
  rw [← LibPtDomain.emb_self K p]; exact hm_ext_list α β hc hx p.1

end Pol
end LibRingHm

#print axioms LibRingHm.hm_neg
#print axioms LibRingHm.hm_castN
#print axioms LibRingHm.hm_pw
#print axioms LibRingHm.hm_sum_rng
#print axioms LibRingHm.hm_ghost
#print axioms LibRingHm.hcomp
#print axioms LibRingHm.hid
#print axioms LibRingHm.el
#print axioms LibRingHm.el_add
#print axioms LibRingHm.el_mulC
#print axioms LibRingHm.el_mul
#print axioms LibRingHm.el_trim
#print axioms LibRingHm.el_emb
#print axioms LibRingHm.evH
#print axioms LibRingHm.evH_C
#print axioms LibRingHm.evH_X
#print axioms LibRingHm.cH
#print axioms LibRingHm.hm_ext_list
#print axioms LibRingHm.hm_ext
