/-
  lib/FrobTower.lean — T46 shared library: the polynomial rings Z[X_0, …, X_(m−1)] with their Frobenius lift, and evaluation
  in an arbitrary commutative ring.
    intFR             the integers with σ = id (Fermat: a ≡ a^p mod p) and exact division by p
    tw m              Z[X_0, …, X_(m−1)] as an iterated polynomial ring, with σ(X_i) = X_i^p
    vr m i            the variable X_i (zero for i ≥ m);  sig_vr: σ(X_i) = X_i^p
    evT L v m         the homomorphism to a commutative ring L with X_i ↦ v_i;  evT_vr: its values on the variables
    tw_ext            two homomorphisms to L that agree on the variables are equal
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobRing
import lib.CastZ

namespace LibFrobTower
open DetChain LibRing LibZp LibPolyCRing LibPolyEv LibInt LibFrobLift LibRingHm LibFrobRing LibCastZ

/-! ## The integers -/

theorem castN_int : ∀ n : Nat, castN intR n = Int.ofNat n
  | 0 => rfl
  | n + 1 => by
    show (1 : Int) + castN intR n = Int.ofNat (n + 1)
    rw [castN_int n]
    show Int.ofNat (1 + n) = Int.ofNat (n + 1)
    rw [show 1 + n = n + 1 by lib_nat]

def Lf (k : Nat) (a : Int) : Prop := Div intR (castN intR (k + 2)) 1 (sub intR a (pw intR a (k + 2)))

theorem lf_nat (k : Nat) (hp : Prime1 (k + 1)) : ∀ n : Nat, Lf k (castN intR n)
  | 0 => ⟨intR.zero, by
      show intR.add intR.zero (intR.neg (intR.mul (pw intR intR.zero (k + 1)) intR.zero)) = _
      generalize pw intR intR.zero (k + 1) = u; lib_ring⟩
  | n + 1 => by
    obtain ⟨t, ht⟩ := lf_nat k hp n
    obtain ⟨u, hu⟩ := frob_add_div intR k hp intR.one (castN intR n)
    rw [LibFermat.pw_one] at hu
    refine ⟨intR.add t (intR.neg u), ?_⟩
    show sub intR (intR.add intR.one (castN intR n)) (pw intR (intR.add intR.one (castN intR n)) (k + 2)) = _
    generalize pw intR (intR.add intR.one (castN intR n)) (k + 2) = A at hu ⊢
    generalize pw intR (castN intR n) (k + 2) = B at hu ht ⊢
    generalize castN intR n = c at hu ht ⊢
    generalize pw intR (castN intR (k + 2)) 1 = Q at hu ht ⊢
    have z : sub intR (intR.add intR.one c) A = intR.add (sub intR c B) (intR.neg (sub intR A (intR.add intR.one B))) := by
      unfold sub; lib_ring
    rw [z, ht, hu]; lib_ring

theorem lf_neg (k : Nat) (hp : Prime1 (k + 1)) (a : Int) (h : Lf k a) : Lf k (intR.neg a) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨u, hu⟩ := frob_add_div intR k hp a (intR.neg a)
  have h0 : pw intR (intR.add a (intR.neg a)) (k + 2) = intR.zero := by
    show intR.mul (pw intR (intR.add a (intR.neg a)) (k + 1)) (intR.add a (intR.neg a)) = intR.zero
    generalize pw intR (intR.add a (intR.neg a)) (k + 1) = w; lib_ring
  rw [h0] at hu
  refine ⟨intR.add u (intR.neg t), ?_⟩
  generalize pw intR (intR.neg a) (k + 2) = A at hu ⊢
  generalize pw intR a (k + 2) = B at hu ht ⊢
  generalize pw intR (castN intR (k + 2)) 1 = Q at hu ht ⊢
  have z : sub intR (intR.neg a) A = intR.add (sub intR intR.zero (intR.add B A)) (intR.neg (sub intR a B)) := by
    unfold sub; lib_ring
  rw [z, ht, hu]; lib_ring

theorem lf_all (k : Nat) (hp : Prime1 (k + 1)) : ∀ a : Int, Lf k a
  | .ofNat n => by rw [← castN_int n]; exact lf_nat k hp n
  | .negSucc n => by
    have h := lf_neg k hp _ (lf_nat k hp (n + 1))
    rw [castN_int] at h; exact h

/-- Exact division of an integer by p. -/
def dqZ (p : Nat) : Int → Int
  | .ofNat n => Int.ofNat (LibMod.dv p n)
  | .negSucc n => intR.neg (Int.ofNat (LibMod.dv p (n + 1)))

theorem dqZ_mul (k : Nat) (a : Int) : dqZ (k + 2) (intR.mul (castN intR (k + 2)) a) = a := by
  rw [castN_int]
  have e : ∀ m, LibMod.dv (k + 2) ((k + 2) * m) = m := fun m =>
    (LibMod.md_unique (n := k + 2) (q := m) (r := 0) (Nat.succ_le_succ (Nat.zero_le _)) rfl).2
  cases a with
  | ofNat n => exact congrArg Int.ofNat (e n)
  | negSucc n =>
    show intR.neg (Int.ofNat (LibMod.dv (k + 2) ((k + 2) * (n + 1)))) = Int.negSucc n
    rw [e]; rfl

/-- **The integers.** -/
def intFR (k : Nat) (hp : Prime1 (k + 1)) : FR k intR := ⟨hid intR, lf_all k hp, dqZ (k + 2), dqZ_mul k⟩

/-! ## The tower -/

/-- A ring with decidable equality and a Frobenius lift. -/
structure Bd (k : Nat) where
  T : Type
  dec : DecidableEq T
  K : CRing T
  F : FR k K

def nx {k : Nat} (hp : Prime1 (k + 1)) (B : Bd k) : Bd k :=
  letI := B.dec
  ⟨Pt B.K, fun a b => decidable_of_iff (a.1 = b.1) ⟨Subtype.ext, congrArg Subtype.val⟩, polyR B.K, polyFR hp B.F⟩

variable {k : Nat} (hp : Prime1 (k + 1))

/-- Z[X_0, …, X_(m−1)]. -/
def tw : Nat → Bd k
  | 0 => ⟨Int, inferInstance, intR, intFR k hp⟩
  | m + 1 => nx hp (tw m)

def vr : ∀ m : Nat, Nat → (tw hp m).T
  | 0, _ => (0 : Int)
  | m + 1, i => letI := (tw hp m).dec
    cond (Nat.beq i m) (Xp (tw hp m).K) (Cp (tw hp m).K (vr m i))

theorem zero_pw {R : Type} (K : CRing R) (n : Nat) : pw K K.zero (n + 1) = K.zero := by
  show K.mul (pw K K.zero n) K.zero = K.zero
  generalize pw K K.zero n = u; lib_ring

/-- **σ(X_i) = X_i^p.** -/
theorem sig_vr : ∀ m i : Nat, (tw hp m).F.σ.f (vr hp m i) = pw (tw hp m).K (vr hp m i) (k + 2)
  | 0, _ => (zero_pw intR (k + 1)).symm
  | m + 1, i => by
    letI := (tw hp m).dec
    show (sigP (tw hp m).F).f (cond (Nat.beq i m) _ _) = pw (polyR (tw hp m).K) (cond (Nat.beq i m) _ _) (k + 2)
    cases Nat.beq i m with
    | true => exact evH_X _ _
    | false =>
      show (sigP (tw hp m).F).f (Cp (tw hp m).K (vr hp m i)) = pw (polyR (tw hp m).K) (Cp (tw hp m).K (vr hp m i)) (k + 2)
      rw [LibPtFrob.Cp_pw, ← sig_vr m i]
      exact evH_C _ _ _

section Ev
variable {S : Type} (L : CRing S)

/-- The homomorphism Z → L. -/
def zH : Hm intR L := ⟨castZ L, castZ_add L, castZ_mul L, by show L.add L.one L.zero = L.one; lib_ring, rfl⟩

def evT (v : Nat → S) : ∀ m : Nat, Hm (tw hp m).K L
  | 0 => zH L
  | m + 1 => letI := (tw hp m).dec
    evH (evT v m) (v m)

theorem evT_vr (v : Nat → S) : ∀ m i : Nat, i < m → (evT hp L v m).f (vr hp m i) = v i
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | m + 1, i, h => by
    letI := (tw hp m).dec
    show (evH (evT hp L v m) (v m)).f (cond (Nat.beq i m) _ _) = v i
    cases e : Nat.beq i m with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact evH_X _ _
    | false =>
      refine (evH_C _ _ _).trans (evT_vr v m i ?_)
      cases Nat.lt_or_ge i m with
      | inl q => exact q
      | inr q => exact absurd (Nat.le_antisymm (Nat.le_of_lt_succ h) q) (Nat.ne_of_beq_eq_false e)

theorem zH_ext (α : Hm intR L) : ∀ a : Int, α.f a = castZ L a
  | .ofNat n => by rw [← castN_int n, hm_castN, castN_int]; rfl
  | .negSucc n => by
    show α.f (intR.neg (Int.ofNat (n + 1))) = L.neg (castN L (n + 1))
    rw [hm_neg, ← castN_int (n + 1), hm_castN]

theorem beq_refl' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_refl' n

/-- **Homomorphisms from Z[X_0, …, X_(m−1)] are determined by the variables.** -/
theorem tw_ext : ∀ (m : Nat) (α β : Hm (tw hp m).K L), (∀ i, i < m → α.f (vr hp m i) = β.f (vr hp m i)) → ∀ a, α.f a = β.f a
  | 0, α, β, _, a => (zH_ext L α a).trans (zH_ext L β a).symm
  | m + 1, α, β, h, a => by
    letI := (tw hp m).dec
    have ev : ∀ i, i < m → vr hp (m + 1) i = Cp (tw hp m).K (vr hp m i) := fun i hi => by
      show cond (Nat.beq i m) _ _ = _
      cases e : Nat.beq i m with
      | true => exact absurd (Nat.eq_of_beq_eq_true e ▸ hi) (Nat.lt_irrefl m)
      | false => rfl
    refine hm_ext α β (fun c => ?_) ?_ a
    · exact tw_ext m (hcomp α (cH (tw hp m).K)) (hcomp β (cH (tw hp m).K)) (fun i hi => by
        show α.f (Cp (tw hp m).K (vr hp m i)) = β.f (Cp (tw hp m).K (vr hp m i))
        rw [← ev i hi]; exact h i (Nat.lt_succ_of_lt hi)) c
    · have e : vr hp (m + 1) m = Xp (tw hp m).K := by
        show cond (Nat.beq m m) _ _ = _
        rw [beq_refl']; rfl
      rw [← e]; exact h m (Nat.lt_succ_self m)

end Ev
end LibFrobTower

#print axioms LibFrobTower.castN_int
#print axioms LibFrobTower.Lf
#print axioms LibFrobTower.lf_nat
#print axioms LibFrobTower.lf_neg
#print axioms LibFrobTower.lf_all
#print axioms LibFrobTower.dqZ
#print axioms LibFrobTower.dqZ_mul
#print axioms LibFrobTower.intFR
#print axioms LibFrobTower.nx
#print axioms LibFrobTower.tw
#print axioms LibFrobTower.vr
#print axioms LibFrobTower.zero_pw
#print axioms LibFrobTower.sig_vr
#print axioms LibFrobTower.zH
#print axioms LibFrobTower.evT
#print axioms LibFrobTower.evT_vr
#print axioms LibFrobTower.zH_ext
#print axioms LibFrobTower.beq_refl'
#print axioms LibFrobTower.tw_ext
