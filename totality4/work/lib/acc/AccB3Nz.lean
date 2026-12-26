/-
  lib/acc/AccB3Nz.lean — T46 shared library, P vs NP cell 5' (round 962, W66quad Q1). **The third count bit has
  nonzero F4 product functional on every assignment with four zero positions.** b3f: bit 2 of the count (period 8).
  Jb4 x y w u beta: J = 0 at the four distinct positions, non-kill elsewhere. Four differentiation steps (cstep,
  with step and cntB_upd) turn the functional into that of (z x and z y and z w and z u) and D^4 b3f, and
  D^4 b3f = 1 everywhere (d4_b3: b3f c xor b3f (c + 4), the middle binomials being even), so the functional equals
  that of the AND of the four positions, which is nonzero (AccB3Lf.and_nz). b3_nz. Lean 4 core only, proofs by
  hand, no axioms.
-/
import lib.acc.AccB3Lf
namespace LibAccB3Nz
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr)
open LibAccSubXor (upd cntB)
open LibAccB3Lf (der upd_ne upd_self upd_comm Cg)

def b3f : Nat → Bool
  | 0 => false
  | 1 => false
  | 2 => false
  | 3 => false
  | 4 => true
  | 5 => true
  | 6 => true
  | 7 => true
  | m + 8 => b3f m

/-- discrete difference over xor. -/
def D (B : Nat → Bool) : Nat → Bool := fun c => xor (B c) (B (c + 1))

theorem d4_b3 : ∀ c, D (D (D (D b3f))) c = true
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | 4 => rfl
  | 5 => rfl
  | 6 => rfl
  | 7 => rfl
  | c + 8 => d4_b3 c

theorem cntB_congr' (x y : Nat → Bool) : ∀ n, (∀ k, x k = y k) → cntB x n = cntB y n
  | 0, _ => rfl
  | n + 1, h => by
    show cntB x n + cond (x n) 1 0 = cntB y n + cond (y n) 1 0
    rw [cntB_congr' x y n h, h n]

theorem cntB_upd (w : Nat → Bool) (p : Nat) (b : Bool) : ∀ n, p < n →
    cntB (upd w p b) n = cntB (upd w p false) n + cond b 1 0
  | 0, h => absurd h (Nat.not_lt_zero p)
  | n + 1, h => by
    show cntB (upd w p b) n + cond (upd w p b n) 1 0 = cntB (upd w p false) n + cond (upd w p false n) 1 0 + cond b 1 0
    match Nat.lt_or_ge p n with
    | .inl hl =>
      rw [cntB_upd w p b n hl, upd_ne w p n b (Nat.ne_of_gt hl), upd_ne w p n false (Nat.ne_of_gt hl)]
      generalize cntB (upd w p false) n = A; generalize cond (w n) 1 0 = C; generalize cond b 1 0 = E; lib_nat
    | .inr hg =>
      have e : p = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      subst e
      rw [upd_self, upd_self, LibAccSubXor.cnt_updk w p b p (Nat.le_refl p), LibAccSubXor.cnt_updk w p false p (Nat.le_refl p)]
      show cntB w p + cond b 1 0 = cntB w p + 0 + cond b 1 0
      rfl

/-- **One differentiation step for a counted function.** -/
theorem step (n p : Nat) (hp : p < n) (A : (Nat → Bool) → Bool) (κ : (Nat → Bool) → (Nat → Bool)) (B : Nat → Bool)
    (hA : ∀ z b, A (upd z p b) = A z) (hκ : ∀ z b i, κ (upd z p b) i = upd (κ z) p b i) (z : Nat → Bool) :
    der p (fun z => A z && B (cntB (κ z) n)) z = ((z p && A z) && D B (cntB (upd (κ z) p false) n)) := by
  show (z p && xor (A (upd z p false) && B (cntB (κ (upd z p false)) n)) (A (upd z p true) && B (cntB (κ (upd z p true)) n))) = _
  rw [hA, hA, cntB_congr' _ _ n (hκ z false), cntB_congr' _ _ n (hκ z true), cntB_upd (κ z) p true n hp,
    cntB_upd (κ z) p false n hp]
  show (z p && xor (A z && B (cntB (upd (κ z) p false) n + 0)) (A z && B (cntB (upd (κ z) p false) n + 1)))
    = ((z p && A z) && xor (B (cntB (upd (κ z) p false) n)) (B (cntB (upd (κ z) p false) n + 1)))
  rw [Nat.add_zero]
  cases z p <;> cases A z <;> rfl

theorem cstep (J : Nat → Nat) (n p : Nat) (hJ : J p = 0) (hp : p < n) (A : (Nat → Bool) → Bool)
    (κ : (Nat → Bool) → (Nat → Bool)) (B : Nat → Bool)
    (hAc : ∀ z z', (∀ i, z i = z' i) → A z = A z') (hκc : ∀ z z', (∀ i, z i = z' i) → ∀ i, κ z i = κ z' i)
    (hA : ∀ z b, A (upd z p b) = A z) (hκ : ∀ z b i, κ (upd z p b) i = upd (κ z) p b i) :
    Lf J n (fun z => A z && B (cntB (κ z) n))
      = Lf J n (fun z => (z p && A z) && D B (cntB (upd (κ z) p false) n)) := by
  rw [LibAccB3Lf.Lf_der J p hJ n hp _ (fun z z' h => by
    show (A z && B (cntB (κ z) n)) = (A z' && B (cntB (κ z') n))
    rw [hAc z z' h, cntB_congr' _ _ n (hκc z z' h)])]
  exact Lf_congr J n _ _ (fun z => step n p hp A κ B hA hκ z)

def q4 (x y w u : Nat) : Nat → Bool := fun i => Nat.beq i x || Nat.beq i y || Nat.beq i w || Nat.beq i u

/-- the four-zero assignment. -/
def Jb4 (x y w u : Nat) (β : Nat → Bool) : Nat → Nat := fun i => cond (q4 x y w u i) 0 (cond (β i) 2 1)

theorem andQ_true (q z : Nat → Bool) : ∀ m, LibAccB3Lf.andQ q z m = true → ∀ i, i < m → q i = true → z i = true
  | 0, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | m + 1, h, i, hi, hq => by
    have h' : (LibAccB3Lf.andQ q z m && (!q m || z m)) = true := h
    cases ha : LibAccB3Lf.andQ q z m
    · rw [ha] at h'; exact Bool.noConfusion h'
    · rw [ha] at h'
      match Nat.lt_or_ge i m with
      | .inl hl => exact andQ_true q z m ha i hl hq
      | .inr hg =>
        have e : i = m := Nat.le_antisymm (Nat.le_of_lt_succ hi) hg
        rw [e] at hq ⊢; rw [hq] at h'; exact h'

theorem andQ_of (q z : Nat → Bool) : ∀ m, (∀ i, i < m → q i = true → z i = true) → LibAccB3Lf.andQ q z m = true
  | 0, _ => rfl
  | m + 1, h => by
    show (LibAccB3Lf.andQ q z m && (!q m || z m)) = true
    rw [andQ_of q z m (fun i hi hq => h i (Nat.lt_succ_of_lt hi) hq)]
    cases hq : q m
    · rfl
    · rw [h m (Nat.lt_succ_self m) hq]; rfl

theorem q4_cases (x y w u i : Nat) (h : q4 x y w u i = true) : i = x ∨ i = y ∨ i = w ∨ i = u := by
  unfold q4 at h
  cases h1 : Nat.beq i x
  · cases h2 : Nat.beq i y
    · cases h3 : Nat.beq i w
      · cases h4 : Nat.beq i u
        · rw [h1, h2, h3, h4] at h; exact Bool.noConfusion h
        · exact .inr (.inr (.inr (Nat.eq_of_beq_eq_true h4)))
      · exact .inr (.inr (.inl (Nat.eq_of_beq_eq_true h3)))
    · exact .inr (.inl (Nat.eq_of_beq_eq_true h2))
  · exact .inl (Nat.eq_of_beq_eq_true h1)

theorem and4_eq (x y w u n : Nat) (hx : x < n) (hy : y < n) (hw : w < n) (hu : u < n) (z : Nat → Bool) :
    (z u && (z w && (z y && (z x && true)))) = LibAccB3Lf.andQ (q4 x y w u) z n := by
  cases hz : LibAccB3Lf.andQ (q4 x y w u) z n
  · cases e1 : z u <;> cases e2 : z w <;> cases e3 : z y <;> cases e4 : z x <;> try rfl
    have := andQ_of (q4 x y w u) z n (fun i _ hq => by
      match q4_cases x y w u i hq with
      | .inl e => rw [e]; exact e4
      | .inr (.inl e) => rw [e]; exact e3
      | .inr (.inr (.inl e)) => rw [e]; exact e2
      | .inr (.inr (.inr e)) => rw [e]; exact e1)
    rw [hz] at this; exact Bool.noConfusion this
  · have t := andQ_true (q4 x y w u) z n hz
    have qx : q4 x y w u x = true := by unfold q4; rw [LibMod.beq_self]; rfl
    have qy : q4 x y w u y = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq y x <;> rfl
    have qw : q4 x y w u w = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq w x <;> cases Nat.beq w y <;> rfl
    have qu : q4 x y w u u = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq u x <;> cases Nat.beq u y <;> cases Nat.beq u w <;> rfl
    rw [t u hu qu, t w hw qw, t y hy qy, t x hx qx]; rfl

theorem jb4_zero (x y w u : Nat) (β : Nat → Bool) (i : Nat) (h : q4 x y w u i = true) : Jb4 x y w u β i = 0 := by
  show cond (q4 x y w u i) 0 (cond (β i) 2 1) = 0
  rw [h]; rfl

theorem jb4_nk (x y w u : Nat) (β : Nat → Bool) (i : Nat) (h : q4 x y w u i = false) : pw (Jb4 x y w u β i) ≠ .o := by
  show pw (cond (q4 x y w u i) 0 (cond (β i) 2 1)) ≠ .o
  rw [h]; cases β i <;> exact F4.noConfusion

/-- **Q1: the third count bit has nonzero product functional on every four-zero assignment.** -/
theorem b3_nz (x y w u n : Nat) (β : Nat → Bool) (hx : x < n) (hy : y < n) (hw : w < n) (hu : u < n)
    (dxy : x ≠ y) (dxw : x ≠ w) (dxu : x ≠ u) (dyw : y ≠ w) (dyu : y ≠ u) (dwu : w ≠ u) :
    Lf (Jb4 x y w u β) n (fun z => b3f (cntB z n)) ≠ .z := by
  have qx : q4 x y w u x = true := by unfold q4; rw [LibMod.beq_self]; rfl
  have qy : q4 x y w u y = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq y x <;> rfl
  have qw : q4 x y w u w = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq w x <;> cases Nat.beq w y <;> rfl
  have qu : q4 x y w u u = true := by unfold q4; rw [LibMod.beq_self]; cases Nat.beq u x <;> cases Nat.beq u y <;> cases Nat.beq u w <;> rfl
  let J := Jb4 x y w u β
  have e1 := cstep J n x (jb4_zero x y w u β x qx) hx (fun _ => true) (fun z => z) b3f
    (fun _ _ _ => rfl) (fun z z' h i => h i) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have e2 := cstep J n y (jb4_zero x y w u β y qy) hy (fun z => z x && true) (fun z => upd z x false) (D b3f)
    (fun z z' h => by show (z x && true) = (z' x && true); rw [h x])
    (fun z z' h => LibAccB3Lf.upd_congr z z' x false h)
    (fun z b => by show (upd z y b x && true) = (z x && true); rw [upd_ne z y x b dxy])
    (fun z b i => upd_comm z x y false b dxy i)
  have e3 := cstep J n w (jb4_zero x y w u β w qw) hw (fun z => z y && (z x && true))
    (fun z => upd (upd z x false) y false) (D (D b3f))
    (fun z z' h => by show (z y && (z x && true)) = (z' y && (z' x && true)); rw [h x, h y])
    (fun z z' h => LibAccB3Lf.upd_congr _ _ y false (LibAccB3Lf.upd_congr z z' x false h))
    (fun z b => by
      show (upd z w b y && (upd z w b x && true)) = (z y && (z x && true))
      rw [upd_ne z w y b dyw, upd_ne z w x b dxw])
    (fun z b i => (LibAccB3Lf.upd_congr _ _ y false (fun j => upd_comm z x w false b dxw j) i).trans
      (upd_comm (upd z x false) y w false b dyw i))
  have e4 := cstep J n u (jb4_zero x y w u β u qu) hu (fun z => z w && (z y && (z x && true)))
    (fun z => upd (upd (upd z x false) y false) w false) (D (D (D b3f)))
    (fun z z' h => by show (z w && (z y && (z x && true))) = (z' w && (z' y && (z' x && true))); rw [h x, h y, h w])
    (fun z z' h => LibAccB3Lf.upd_congr _ _ w false (LibAccB3Lf.upd_congr _ _ y false (LibAccB3Lf.upd_congr z z' x false h)))
    (fun z b => by
      show (upd z u b w && (upd z u b y && (upd z u b x && true))) = (z w && (z y && (z x && true)))
      rw [upd_ne z u w b dwu, upd_ne z u y b dyu, upd_ne z u x b dxu])
    (fun z b i =>
      (LibAccB3Lf.upd_congr _ _ w false (fun j =>
        (LibAccB3Lf.upd_congr _ _ y false (fun k => upd_comm z x u false b dxu k) j).trans
          (upd_comm (upd z x false) y u false b dyu j)) i).trans
      (upd_comm (upd (upd z x false) y false) w u false b dwu i))
  have e0 : Lf J n (fun z => b3f (cntB z n)) = Lf J n (fun z => (fun _ => true) z && b3f (cntB ((fun z => z) z) n)) :=
    Lf_congr J n _ _ (fun _ => rfl)
  have fin : Lf J n (fun z => (z u && (z w && (z y && (z x && true))))
      && D (D (D (D b3f))) (cntB (upd (upd (upd (upd z x false) y false) w false) u false) n))
      = Lf J n (fun z => LibAccB3Lf.andQ (q4 x y w u) z n) :=
    Lf_congr J n _ _ (fun z => by rw [d4_b3, Bool.and_true]; exact and4_eq x y w u n hx hy hw hu z)
  rw [e0, e1.trans (e2.trans (e3.trans (e4.trans fin)))]
  exact LibAccB3Lf.and_nz J (q4 x y w u) (jb4_zero x y w u β) (jb4_nk x y w u β) n _ (fun _ => rfl)

end LibAccB3Nz

#print axioms LibAccB3Nz.d4_b3
#print axioms LibAccB3Nz.cntB_congr'
#print axioms LibAccB3Nz.cntB_upd
#print axioms LibAccB3Nz.step
#print axioms LibAccB3Nz.cstep
#print axioms LibAccB3Nz.andQ_true
#print axioms LibAccB3Nz.andQ_of
#print axioms LibAccB3Nz.q4_cases
#print axioms LibAccB3Nz.and4_eq
#print axioms LibAccB3Nz.jb4_zero
#print axioms LibAccB3Nz.jb4_nk
#print axioms LibAccB3Nz.b3_nz
