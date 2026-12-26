/-
  lib/acc/AccB3Lf.lean — T46 shared library, P vs NP cell 5' (round 961, W66quad Q1 part 1). **The F4 product
  functional of an AND of the zero positions.** andQ q z m: all positions i < m with q i hold. If J vanishes on q
  and every other position is non-kill (w^(J i) != 1), the product functional of andQ is nonzero (and_nz): it equals
  the product of the factors 1 + w^(J i) over the other positions. Lf_der: at a position p with J p = 0 the
  functional of f equals that of its discrete derivative der p f (z p and f(z, p := 0) xor f(z, p := 1)), for f
  respecting pointwise equality (Cg). Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccM3Lf
namespace LibAccB3Lf
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr)
open LibAccSubXor (upd)

def andQ (q : Nat → Bool) (z : Nat → Bool) : Nat → Bool
  | 0 => true
  | m + 1 => andQ q z m && (!q m || z m)

theorem andQ_upd (q : Nat → Bool) (z : Nat → Bool) (k : Nat) (b : Bool) : ∀ m, m ≤ k → andQ q (upd z k b) m = andQ q z m
  | 0, _ => rfl
  | m + 1, h => by
    show (andQ q (upd z k b) m && (!q m || upd z k b m)) = (andQ q z m && (!q m || z m))
    rw [andQ_upd q z k b m (Nat.le_of_succ_le h)]
    have : upd z k b m = z m := by
      show cond (Nat.beq m k) b (z m) = z m
      cases hb : Nat.beq m k
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb ▸ h) (Nat.not_succ_le_self k)
    rw [this]

theorem upd_self (z : Nat → Bool) (m : Nat) (b : Bool) : upd z m b m = b := by
  show cond (Nat.beq m m) b (z m) = b
  rw [LibMod.beq_self]; rfl

theorem Lf_false (J : Nat → Nat) : ∀ m (f : (Nat → Bool) → Bool), (∀ z, f z = false) → Lf J m f = .z
  | 0, f, h => by show bf (f (fun _ => false)) = .z; rw [h]; rfl
  | m + 1, f, h => by
    show add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true))) = .z
    rw [Lf_false J m _ (fun y => h _), Lf_false J m _ (fun y => h _)]
    cases pw (J m) <;> rfl

/-- **The AND of the zero positions has nonzero product functional.** -/
theorem and_nz (J : Nat → Nat) (q : Nat → Bool) (hQ : ∀ i, q i = true → J i = 0)
    (hN : ∀ i, q i = false → pw (J i) ≠ .o) :
    ∀ m (f : (Nat → Bool) → Bool), (∀ z, f z = andQ q z m) → Lf J m f ≠ .z
  | 0, f, h => by
    show bf (f (fun _ => false)) ≠ .z
    rw [h]; exact F4.noConfusion
  | m + 1, f, h => by
    show add (mul (pw (J m)) (Lf J m (fun y => f (upd y m false)))) (Lf J m (fun y => f (upd y m true))) ≠ .z
    have hb : ∀ b z, f (upd z m b) = (andQ q z m && (!q m || b)) := fun b z => by
      rw [h]
      show (andQ q (upd z m b) m && (!q m || upd z m b m)) = _
      rw [andQ_upd q z m b m (Nat.le_refl m), upd_self]
    cases hq : q m
    · have e : ∀ b, Lf J m (fun y => f (upd y m b)) = Lf J m (fun y => andQ q y m) := fun b =>
        Lf_congr J m _ _ (fun z => by rw [hb b z, hq]; show (andQ q z m && true) = _; rw [Bool.and_true])
      rw [e false, e true]
      have L := and_nz J q hQ hN m (fun y => andQ q y m) (fun _ => rfl)
      have P := hN m hq
      generalize Lf J m (fun y => andQ q y m) = X at L ⊢
      generalize pw (J m) = p at P ⊢
      cases p <;> cases X <;> first | exact absurd rfl L | exact absurd rfl P | exact F4.noConfusion
    · have e0 : Lf J m (fun y => f (upd y m false)) = .z :=
        Lf_false J m _ (fun z => by rw [hb false z, hq]; show (andQ q z m && false) = false; rw [Bool.and_false])
      have e1 : Lf J m (fun y => f (upd y m true)) = Lf J m (fun y => andQ q y m) :=
        Lf_congr J m _ _ (fun z => by rw [hb true z, hq]; show (andQ q z m && true) = _; rw [Bool.and_true])
      rw [e0, e1, hQ m hq]
      have L := and_nz J q hQ hN m (fun y => andQ q y m) (fun _ => rfl)
      generalize Lf J m (fun y => andQ q y m) = X at L ⊢
      cases X <;> first | exact absurd rfl L | exact F4.noConfusion

def Cg (f : (Nat → Bool) → Bool) : Prop := ∀ z z', (∀ i, z i = z' i) → f z = f z'

theorem upd_comm (z : Nat → Bool) (p m : Nat) (c b : Bool) (h : p ≠ m) :
    ∀ i, upd (upd z m b) p c i = upd (upd z p c) m b i := fun i => by
  show cond (Nat.beq i p) c (cond (Nat.beq i m) b (z i)) = cond (Nat.beq i m) b (cond (Nat.beq i p) c (z i))
  cases h1 : Nat.beq i p <;> cases h2 : Nat.beq i m
  · rfl
  · rfl
  · rfl
  · exact absurd ((Nat.eq_of_beq_eq_true h1).symm.trans (Nat.eq_of_beq_eq_true h2)) h

theorem upd_upd (z : Nat → Bool) (m : Nat) (b c : Bool) : ∀ i, upd (upd z m b) m c i = upd z m c i := fun i => by
  show cond (Nat.beq i m) c (cond (Nat.beq i m) b (z i)) = cond (Nat.beq i m) c (z i)
  cases Nat.beq i m <;> rfl

theorem upd_congr (z z' : Nat → Bool) (m : Nat) (b : Bool) (h : ∀ i, z i = z' i) : ∀ i, upd z m b i = upd z' m b i :=
  fun i => by show cond (Nat.beq i m) b (z i) = cond (Nat.beq i m) b (z' i); rw [h i]

theorem upd_ne (z : Nat → Bool) (m p : Nat) (b : Bool) (h : p ≠ m) : upd z m b p = z p := by
  show cond (Nat.beq p m) b (z p) = z p
  cases hb : Nat.beq p m
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- the discrete derivative at p, supported on z p = true. -/
def der (p : Nat) (f : (Nat → Bool) → Bool) : (Nat → Bool) → Bool :=
  fun z => z p && xor (f (upd z p false)) (f (upd z p true))

theorem der_cg (p : Nat) (f : (Nat → Bool) → Bool) (hf : Cg f) : Cg (der p f) := fun z z' h => by
  show (z p && xor (f (upd z p false)) (f (upd z p true))) = (z' p && xor (f (upd z' p false)) (f (upd z' p true)))
  rw [h p, hf _ _ (upd_congr z z' p false h), hf _ _ (upd_congr z z' p true h)]

/-- **A zero position turns the functional into that of the derivative.** -/
theorem Lf_der (J : Nat → Nat) (p : Nat) (hJ : J p = 0) : ∀ m, p < m → ∀ f : (Nat → Bool) → Bool, Cg f →
    Lf J m f = Lf J m (der p f)
  | 0, hp, _, _ => absurd hp (Nat.not_lt_zero p)
  | m + 1, hp, f, hf => by
    show add (mul (pw (J m)) (Lf J m (fun z => f (upd z m false)))) (Lf J m (fun z => f (upd z m true)))
      = add (mul (pw (J m)) (Lf J m (fun z => der p f (upd z m false)))) (Lf J m (fun z => der p f (upd z m true)))
    match Nat.lt_or_ge p m with
    | .inl hlt =>
      have hpm : p ≠ m := Nat.ne_of_lt hlt
      have g : ∀ b : Bool, Lf J m (fun z => f (upd z m b)) = Lf J m (fun z => der p f (upd z m b)) := fun b => by
        rw [Lf_der J p hJ m hlt (fun z => f (upd z m b)) (fun z z' h => hf _ _ (upd_congr z z' m b h))]
        refine Lf_congr J m _ _ (fun z => ?_)
        show (z p && xor (f (upd (upd z p false) m b)) (f (upd (upd z p true) m b)))
          = (upd z m b p && xor (f (upd (upd z m b) p false)) (f (upd (upd z m b) p true)))
        rw [upd_ne z m p b hpm, hf _ _ (upd_comm z p m false b hpm), hf _ _ (upd_comm z p m true b hpm)]
      rw [g false, g true]
    | .inr hge =>
      have e : p = m := Nat.le_antisymm (Nat.le_of_lt_succ hp) hge
      subst e
      have d0 : Lf J p (fun z => der p f (upd z p false)) = .z :=
        Lf_false J p _ (fun z => by
          show (upd z p false p && _) = false
          rw [upd_self]; rfl)
      have d1 : Lf J p (fun z => der p f (upd z p true))
          = Lf J p (fun z => xor (f (upd z p false)) (f (upd z p true))) :=
        Lf_congr J p _ _ (fun z => by
          show (upd z p true p && xor (f (upd (upd z p true) p false)) (f (upd (upd z p true) p true))) = _
          rw [upd_self, hf _ _ (upd_upd z p true false), hf _ _ (upd_upd z p true true)]; rfl)
      rw [d0, d1, LibAccM3Lf.Lf_xor, hJ]
      generalize Lf J p (fun z => f (upd z p false)) = X
      generalize Lf J p (fun z => f (upd z p true)) = Y
      cases X <;> cases Y <;> rfl

end LibAccB3Lf

#print axioms LibAccB3Lf.andQ_upd
#print axioms LibAccB3Lf.upd_self
#print axioms LibAccB3Lf.Lf_false
#print axioms LibAccB3Lf.and_nz
#print axioms LibAccB3Lf.upd_comm
#print axioms LibAccB3Lf.upd_upd
#print axioms LibAccB3Lf.upd_congr
#print axioms LibAccB3Lf.upd_ne
#print axioms LibAccB3Lf.der_cg
#print axioms LibAccB3Lf.Lf_der
