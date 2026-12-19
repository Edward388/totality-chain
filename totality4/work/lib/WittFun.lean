/-
  lib/WittFun.lean — T46 shared library: Witt coordinates as a function of prescribed ghost components, in a ring with a
  Frobenius lift and exact division by p (lib/FrobRing).
    Adm Φ             Φ_(n+1) ≡ σ(Φ_n)  (mod p^(n+1))  for all n
    wc F Φ            the coordinates, S_(n+1) = (Φ_(n+1) − w_n(S^p)) / p^(n+1)
    wc_ghost          w_m(wc F Φ) = Φ_m for all m, when Φ is admissible
    wc_uniq           any S with w_m(S) = Φ_m for m ≤ n has S_m = wc F Φ m for m ≤ n
    Ex, evE, Ph       expressions in three Witt vectors built with 0, 1, +, ·, −, and their ghost components
    adm_ph            these are admissible when σ(X_i) = X_i^p for all coordinates
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.FrobRing
import lib.WittUniq

namespace LibWittFun
open DetChain LibRing LibZp LibFrobLift LibRingHm LibFrobRing LibGhostInt LibDworkStep LibWittExist LibWittUniq

section Co
variable {k : Nat} {R : Type} {K : CRing R} (F : FR k K)

/-- Division by p^n. -/
def dqs : Nat → R → R
  | 0, x => x
  | n + 1, x => dqs n (F.dq x)

theorem dqs_mul : ∀ (n : Nat) (a : R), dqs F n (K.mul (pw K (castN K (k + 2)) n) a) = a
  | 0, a => K.one_mul a
  | n + 1, a => by
    show dqs F n (F.dq (K.mul (K.mul (pw K (castN K (k + 2)) n) (castN K (k + 2))) a)) = a
    have e : K.mul (K.mul (pw K (castN K (k + 2)) n) (castN K (k + 2))) a = K.mul (castN K (k + 2)) (K.mul (pw K (castN K (k + 2)) n) a) := by
      generalize pw K (castN K (k + 2)) n = u; generalize castN K (k + 2) = q; lib_ring
    rw [e, F.dq_mul, dqs_mul n a]

/-- The first coordinates up to n. -/
def st (Φ : Nat → R) : Nat → Nat → R
  | 0 => fun _ => Φ 0
  | n + 1 => upd (st Φ n) (n + 1) (dqs F (n + 1) (sub K (Φ (n + 1)) (ghost K k (fun i => pw K (st Φ n i) (k + 2)) n)))

/-- The coordinates with ghost components Φ. -/
def wc (Φ : Nat → R) (n : Nat) : R := st F Φ n n

/-- Admissible ghost components. -/
def Adm (Φ : Nat → R) : Prop := ∀ n, Div K (castN K (k + 2)) (n + 1) (sub K (Φ (n + 1)) (F.σ.f (Φ n)))

def toEndo : Endo K := ⟨F.σ.f, F.σ.add, F.σ.mul, F.σ.one, F.σ.zero⟩

theorem st_ghost (hp : Prime1 (k + 1)) (Φ : Nat → R) (hΦ : Adm F Φ) : ∀ n m, m < n + 1 → ghost K k (st F Φ n) m = Φ m
  | 0, m, hm => by
    cases m with
    | zero => show K.add (K.mul K.one (K.mul K.one (Φ 0))) K.zero = Φ 0; lib_ring
    | succ m => exact absurd (Nat.lt_of_succ_lt_succ hm) (Nat.not_lt_zero m)
  | n + 1, m, hm => by
    have ih := st_ghost hp Φ hΦ n
    have h1 : Div K (castN K (k + 2)) (n + 1) (sub K (Φ (n + 1)) ((toEndo F).f (ghost K k (st F Φ n) n))) := by
      rw [ih n (Nat.lt_succ_self n)]; exact hΦ n
    obtain ⟨s, hs⟩ := dwork_step K (toEndo F) k hp F.lift (st F Φ n) n (Φ (n + 1)) h1
    have e : dqs F (n + 1) (sub K (Φ (n + 1)) (ghost K k (fun i => pw K (st F Φ n i) (k + 2)) n)) = s := by
      rw [hs]
      have z : sub K (K.add (ghost K k (fun i => pw K (st F Φ n i) (k + 2)) n) (K.mul (pw K (castN K (k + 2)) (n + 1)) s))
          (ghost K k (fun i => pw K (st F Φ n i) (k + 2)) n) = K.mul (pw K (castN K (k + 2)) (n + 1)) s := by
        generalize ghost K k (fun i => pw K (st F Φ n i) (k + 2)) n = u
        generalize pw K (castN K (k + 2)) (n + 1) = v
        unfold sub; lib_ring
      rw [z, dqs_mul]
    show ghost K k (upd (st F Φ n) (n + 1) _) m = Φ m
    rw [e]
    cases Nat.lt_or_ge m (n + 1) with
    | inl hlt =>
      rw [ghost_ext K k _ (st F Φ n) m (fun i hi => upd_lt (st F Φ n) (n + 1) s i (Nat.lt_of_lt_of_le hi hlt))]
      exact ih m hlt
    | inr hge =>
      have hm' : m = n + 1 := Nat.le_antisymm (Nat.le_of_lt_succ hm) hge
      rw [hm', ghost_succ, upd_eq, hs,
        ghost_ext K k (fun i => pw K (upd (st F Φ n) (n + 1) s i) (k + 2)) (fun i => pw K (st F Φ n i) (k + 2)) n
          (fun i hi => by show pw K (upd (st F Φ n) (n + 1) s i) (k + 2) = _; rw [upd_lt (st F Φ n) (n + 1) s i hi])]

/-- **The coordinates have the prescribed ghost components.** -/
theorem wc_ghost (hp : Prime1 (k + 1)) (Φ : Nat → R) (hΦ : Adm F Φ) (n : Nat) : ghost K k (wc F Φ) n = Φ n := by
  rw [← st_ghost F hp Φ hΦ n n (Nat.lt_succ_self n)]
  refine ghost_ext K k _ _ n (fun i hi => ?_)
  exact witt_uniq K k (fr_nzd F) (st F Φ i) (st F Φ n) i (fun m hm =>
    (st_ghost F hp Φ hΦ i m hm).trans (st_ghost F hp Φ hΦ n m (Nat.lt_of_lt_of_le hm hi)).symm) i (Nat.lt_succ_self i)

/-- **Uniqueness.** -/
theorem wc_uniq (hp : Prime1 (k + 1)) (Φ : Nat → R) (hΦ : Adm F Φ) (S : Nat → R) (n : Nat) (h : ∀ m, m < n + 1 → ghost K k S m = Φ m) :
    ∀ m, m < n + 1 → S m = wc F Φ m :=
  witt_uniq K k (fr_nzd F) S (wc F Φ) n (fun m hm => (h m hm).trans (wc_ghost F hp Φ hΦ m).symm)

end Co

/-! ## Expressions -/

inductive V3 where
  | x | y | z

/-- Ring expressions in three letters. -/
inductive Ex where
  | v : V3 → Ex
  | zero : Ex
  | one : Ex
  | add : Ex → Ex → Ex
  | mul : Ex → Ex → Ex
  | neg : Ex → Ex

def evE {R : Type} (K : CRing R) (ρ : V3 → R) : Ex → R
  | .v j => ρ j
  | .zero => K.zero
  | .one => K.one
  | .add a b => K.add (evE K ρ a) (evE K ρ b)
  | .mul a b => K.mul (evE K ρ a) (evE K ρ b)
  | .neg a => K.neg (evE K ρ a)

/-- Substitution. -/
def sbE (G : V3 → Ex) : Ex → Ex
  | .v j => G j
  | .zero => .zero
  | .one => .one
  | .add a b => .add (sbE G a) (sbE G b)
  | .mul a b => .mul (sbE G a) (sbE G b)
  | .neg a => .neg (sbE G a)

theorem evE_sb {R : Type} (K : CRing R) (ρ : V3 → R) (G : V3 → Ex) : ∀ E, evE K ρ (sbE G E) = evE K (fun j => evE K ρ (G j)) E
  | .v _ => rfl
  | .zero => rfl
  | .one => rfl
  | .add a b => by show K.add _ _ = K.add _ _; rw [evE_sb K ρ G a, evE_sb K ρ G b]
  | .mul a b => by show K.mul _ _ = K.mul _ _; rw [evE_sb K ρ G a, evE_sb K ρ G b]
  | .neg a => by show K.neg _ = K.neg _; rw [evE_sb K ρ G a]

theorem evE_ext {R : Type} (K : CRing R) (ρ ρ' : V3 → R) (h : ∀ j, ρ j = ρ' j) : ∀ E, evE K ρ E = evE K ρ' E
  | .v j => h j
  | .zero => rfl
  | .one => rfl
  | .add a b => by show K.add _ _ = K.add _ _; rw [evE_ext K ρ ρ' h a, evE_ext K ρ ρ' h b]
  | .mul a b => by show K.mul _ _ = K.mul _ _; rw [evE_ext K ρ ρ' h a, evE_ext K ρ ρ' h b]
  | .neg a => by show K.neg _ = K.neg _; rw [evE_ext K ρ ρ' h a]

theorem evE_hm {R S : Type} {K : CRing R} {L : CRing S} (φ : Hm K L) (ρ : V3 → R) : ∀ E, φ.f (evE K ρ E) = evE L (fun j => φ.f (ρ j)) E
  | .v _ => rfl
  | .zero => φ.zero
  | .one => φ.one
  | .add a b => by show φ.f (K.add _ _) = L.add _ _; rw [φ.add, evE_hm φ ρ a, evE_hm φ ρ b]
  | .mul a b => by show φ.f (K.mul _ _) = L.mul _ _; rw [φ.mul, evE_hm φ ρ a, evE_hm φ ρ b]
  | .neg a => by show φ.f (K.neg _) = L.neg _; rw [hm_neg, evE_hm φ ρ a]

/-- The ghost components of E at three Witt vectors. -/
def Ph {R : Type} (K : CRing R) (k : Nat) (E : Ex) (X : V3 → Nat → R) (n : Nat) : R := evE K (fun j => ghost K k (X j) n) E

section Ad
variable {k : Nat} {R : Type} {K : CRing R} (F : FR k K)

/-- **Expressions in vectors with σ(X_i) = X_i^p have admissible ghost components.** -/
theorem adm_ph (X : V3 → Nat → R) (hX : ∀ j i, F.σ.f (X j i) = pw K (X j i) (k + 2)) : ∀ E, Adm F (Ph K k E X)
  | .v j => fun n => by
    show Div K _ (n + 1) (sub K (ghost K k (X j) (n + 1)) (F.σ.f (ghost K k (X j) n)))
    refine ⟨X j (n + 1), ?_⟩
    rw [ghost_succ, hm_ghost, ghost_ext K k (fun i => F.σ.f (X j i)) (fun i => pw K (X j i) (k + 2)) n (fun i _ => hX j i)]
    generalize ghost K k (fun i => pw K (X j i) (k + 2)) n = u
    generalize pw K (castN K (k + 2)) (n + 1) = v
    unfold sub; lib_ring
  | .zero => fun n => ⟨K.zero, by
      show sub K K.zero (F.σ.f K.zero) = _
      rw [F.σ.zero]; generalize pw K (castN K (k + 2)) (n + 1) = v; unfold sub; lib_ring⟩
  | .one => fun n => ⟨K.zero, by
      show sub K K.one (F.σ.f K.one) = _
      rw [F.σ.one]; generalize pw K (castN K (k + 2)) (n + 1) = v; unfold sub; lib_ring⟩
  | .add a b => fun n => by
    obtain ⟨s, hs⟩ := adm_ph X hX a n
    obtain ⟨t, ht⟩ := adm_ph X hX b n
    refine ⟨K.add s t, ?_⟩
    show sub K (K.add (Ph K k a X (n + 1)) (Ph K k b X (n + 1))) (F.σ.f (K.add (Ph K k a X n) (Ph K k b X n))) = _
    rw [F.σ.add]
    generalize F.σ.f (Ph K k a X n) = a0 at hs ⊢; generalize F.σ.f (Ph K k b X n) = b0 at ht ⊢
    generalize Ph K k a X (n + 1) = a1 at hs ⊢; generalize Ph K k b X (n + 1) = b1 at ht ⊢
    generalize pw K (castN K (k + 2)) (n + 1) = v at hs ht ⊢
    have z : sub K (K.add a1 b1) (K.add a0 b0) = K.add (sub K a1 a0) (sub K b1 b0) := by unfold sub; lib_ring
    rw [z, hs, ht]; lib_ring
  | .mul a b => fun n => by
    obtain ⟨s, hs⟩ := adm_ph X hX a n
    obtain ⟨t, ht⟩ := adm_ph X hX b n
    show Div K _ (n + 1) (sub K (K.mul (Ph K k a X (n + 1)) (Ph K k b X (n + 1))) (F.σ.f (K.mul (Ph K k a X n) (Ph K k b X n))))
    rw [F.σ.mul]
    generalize F.σ.f (Ph K k a X n) = a0 at hs ⊢; generalize F.σ.f (Ph K k b X n) = b0 at ht ⊢
    generalize Ph K k a X (n + 1) = a1 at hs ⊢; generalize Ph K k b X (n + 1) = b1 at ht ⊢
    refine ⟨K.add (K.mul s b1) (K.mul a0 t), ?_⟩
    generalize pw K (castN K (k + 2)) (n + 1) = v at hs ht ⊢
    have z : sub K (K.mul a1 b1) (K.mul a0 b0) = K.add (K.mul (sub K a1 a0) b1) (K.mul a0 (sub K b1 b0)) := by unfold sub; lib_ring
    rw [z, hs, ht]; lib_ring
  | .neg a => fun n => by
    obtain ⟨s, hs⟩ := adm_ph X hX a n
    refine ⟨K.neg s, ?_⟩
    show sub K (K.neg (Ph K k a X (n + 1))) (F.σ.f (K.neg (Ph K k a X n))) = _
    rw [hm_neg]
    generalize F.σ.f (Ph K k a X n) = a0 at hs ⊢
    generalize Ph K k a X (n + 1) = a1 at hs ⊢
    generalize pw K (castN K (k + 2)) (n + 1) = v at hs ⊢
    have z : sub K (K.neg a1) (K.neg a0) = K.neg (sub K a1 a0) := by unfold sub; lib_ring
    rw [z, hs]; lib_ring

end Ad
end LibWittFun

#print axioms LibWittFun.dqs_mul
#print axioms LibWittFun.st_ghost
#print axioms LibWittFun.wc_ghost
#print axioms LibWittFun.wc_uniq
#print axioms LibWittFun.evE_sb
#print axioms LibWittFun.evE_ext
#print axioms LibWittFun.evE_hm
#print axioms LibWittFun.adm_ph
