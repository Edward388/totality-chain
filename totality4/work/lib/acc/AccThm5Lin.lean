/-
  lib/acc/AccThm5Lin.lean — T46 shared library, P vs NP cell 5' (round 581, Yu ladder Y3b). Concrete facts in the
  square-zero algebra A^n (AccSqZero) needed for Yu's Theorem 5: elimination and division by x_i on constants, linear
  forms and variables (Ex_cst, Dx_cst, Ex_lin, Dx_lin, Ex_var, Dx_var), degree bounds under products, Ex and Dx
  (degLe_mul0, degLe_Ex, degLe_Dx, Dx_deg0), scaling of linear forms (cst_mul, lin_smul), char-3 cancellation
  (three_sq), and the support count of a coefficient vector over a field with decidable zero (Fld, scnt, scnt_pos,
  scnt_zeroAt, scnt_smul).
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccALMTop
namespace LibAccThm5Lin
set_option autoImplicit false
open DetChain
open LibAccSqZero (Sq sqR cst var Ex Dx Ex_zero Dx_zero beq_self')
open LibAccTopDeg (degLe degLe_zero degLe_add)
open LibAccALMTop (lin)

variable {R : Type} (K : CRing R)

theorem beq_comm : ∀ a b : Nat, Nat.beq a b = Nat.beq b a
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | _ + 1, 0 => rfl
  | a + 1, b + 1 => beq_comm a b

theorem lt_of_beq_false {x n : Nat} (hx : x < n + 1) (hb : Nat.beq x n = false) : x < n :=
  match Nat.le.dest (Nat.le_of_lt_succ hx) with
  | ⟨0, h⟩ => by
    have e : x = n := h
    rw [e, beq_self'] at hb; exact Bool.noConfusion hb
  | ⟨k + 1, h⟩ => Nat.le.intro ((Nat.succ_add x k).trans h)

/-- c with the x-th coefficient set to zero. -/
def zeroAt (c : Nat → R) (x : Nat) : Nat → R := fun i => cond (Nat.beq i x) K.zero (c i)

theorem lin_congr : ∀ n (c d : Nat → R), (∀ i, i < n → c i = d i) → lin K c n = lin K d n
  | 0, _, _, _ => rfl
  | n + 1, c, d, h => by
    show (lin K c n, cst K (c n) n) = (lin K d n, cst K (d n) n)
    rw [lin_congr n c d (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem cst_zero : ∀ n, cst K K.zero n = (sqR K n).zero
  | 0 => rfl
  | n + 1 => by show (cst K K.zero n, (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero); rw [cst_zero n]

theorem Ex_cst : ∀ n i (a : R), Ex K n i (cst K a n) = cst K a n
  | 0, _, _ => rfl
  | n + 1, i, a => by
    show cond (Nat.beq i n) (cst K a n, (sqR K n).zero) (Ex K n i (cst K a n), Ex K n i (sqR K n).zero) = (cst K a n, (sqR K n).zero)
    cases Nat.beq i n
    · show (Ex K n i (cst K a n), Ex K n i (sqR K n).zero) = _
      rw [Ex_cst n i a, Ex_zero]
    · rfl

theorem Dx_cst : ∀ n i (a : R), Dx K n i (cst K a n) = (sqR K n).zero
  | 0, _, _ => rfl
  | n + 1, i, a => by
    show cond (Nat.beq i n) ((sqR K n).zero, (sqR K n).zero) (Dx K n i (cst K a n), Dx K n i (sqR K n).zero) = ((sqR K n).zero, (sqR K n).zero)
    cases Nat.beq i n
    · show (Dx K n i (cst K a n), Dx K n i (sqR K n).zero) = _
      rw [Dx_cst n i a, Dx_zero]
    · rfl

theorem Ex_lin : ∀ n x (c : Nat → R), x < n → Ex K n x (lin K c n) = lin K (zeroAt K c x) n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, c, hx => by
    show cond (Nat.beq x n) (lin K c n, (sqR K n).zero) (Ex K n x (lin K c n), Ex K n x (cst K (c n) n))
      = (lin K (zeroAt K c x) n, cst K (cond (Nat.beq n x) K.zero (c n)) n)
    cases hb : Nat.beq x n
    · have hx' := lt_of_beq_false hx hb
      show (Ex K n x (lin K c n), Ex K n x (cst K (c n) n)) = _
      rw [Ex_lin n x c hx', Ex_cst, beq_comm n x, hb]; rfl
    · have e : x = n := Nat.eq_of_beq_eq_true hb
      subst e
      show (lin K c x, (sqR K x).zero) = _
      rw [beq_self']
      show (lin K c x, (sqR K x).zero) = (lin K (zeroAt K c x) x, cst K K.zero x)
      rw [cst_zero]
      have q : lin K c x = lin K (zeroAt K c x) x :=
        lin_congr K x _ _ (fun i hi => by
          show c i = cond (Nat.beq i x) K.zero (c i)
          rw [LibAccCube1.beq_lt i x hi]; rfl)
      rw [q]

theorem Dx_lin : ∀ n x (c : Nat → R), x < n → Dx K n x (lin K c n) = cst K (c x) n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, c, hx => by
    show cond (Nat.beq x n) (cst K (c n) n, (sqR K n).zero) (Dx K n x (lin K c n), Dx K n x (cst K (c n) n))
      = (cst K (c x) n, (sqR K n).zero)
    cases hb : Nat.beq x n
    · have hx' := lt_of_beq_false hx hb
      show (Dx K n x (lin K c n), Dx K n x (cst K (c n) n)) = _
      rw [Dx_lin n x c hx', Dx_cst]
    · have e : x = n := Nat.eq_of_beq_eq_true hb
      subst e; rfl

theorem Ex_var : ∀ n x, Ex K n x (var K n x) = (sqR K n).zero
  | 0, _ => rfl
  | n + 1, x => by
    show cond (Nat.beq x n) ((cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).1, (sqR K n).zero)
      (Ex K n x (cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).1,
       Ex K n x (cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).2) = ((sqR K n).zero, (sqR K n).zero)
    cases Nat.beq x n
    · show (Ex K n x (var K n x), Ex K n x (sqR K n).zero) = _
      rw [Ex_var n x, Ex_zero]
    · rfl

theorem Dx_var : ∀ n x, x < n → Dx K n x (var K n x) = (sqR K n).one
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, x, hx => by
    show cond (Nat.beq x n) ((cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).2, (sqR K n).zero)
      (Dx K n x (cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).1,
       Dx K n x (cond (Nat.beq x n) ((sqR K n).zero, (sqR K n).one) (var K n x, (sqR K n).zero)).2) = ((sqR K n).one, (sqR K n).zero)
    cases hb : Nat.beq x n
    · have hx' := lt_of_beq_false hx hb
      show (Dx K n x (var K n x), Dx K n x (sqR K n).zero) = _
      rw [Dx_var n x hx', Dx_zero]
    · rfl

theorem three_sq (h3 : ∀ a : R, K.add a (K.add a a) = K.zero) : ∀ n (t : Sq R n), (sqR K n).add t ((sqR K n).add t t) = (sqR K n).zero
  | 0, t => h3 t
  | n + 1, t => by
    show ((sqR K n).add t.1 ((sqR K n).add t.1 t.1), (sqR K n).add t.2 ((sqR K n).add t.2 t.2)) = ((sqR K n).zero, (sqR K n).zero)
    rw [three_sq h3 n t.1, three_sq h3 n t.2]

theorem cst_mul : ∀ n (a b : R), (sqR K n).mul (cst K a n) (cst K b n) = cst K (K.mul a b) n
  | 0, _, _ => rfl
  | n + 1, a, b => by
    show ((sqR K n).mul (cst K a n) (cst K b n), (sqR K n).add ((sqR K n).mul (cst K a n) (sqR K n).zero) ((sqR K n).mul (sqR K n).zero (cst K b n)))
      = (cst K (K.mul a b) n, (sqR K n).zero)
    rw [cst_mul n a b]
    have z : (sqR K n).add ((sqR K n).mul (cst K a n) (sqR K n).zero) ((sqR K n).mul (sqR K n).zero (cst K b n)) = (sqR K n).zero := by
      let A := sqR K n; show A.add (A.mul (cst K a n) A.zero) (A.mul A.zero (cst K b n)) = A.zero; lib_ring
    rw [z]

theorem lin_smul (a : R) (c : Nat → R) : ∀ n, lin K (fun i => K.mul a (c i)) n = (sqR K n).mul (cst K a n) (lin K c n)
  | 0 => by show K.zero = K.mul a K.zero; lib_ring
  | n + 1 => by
    show (lin K (fun i => K.mul a (c i)) n, cst K (K.mul a (c n)) n)
      = ((sqR K n).mul (cst K a n) (lin K c n), (sqR K n).add ((sqR K n).mul (cst K a n) (cst K (c n) n)) ((sqR K n).mul (sqR K n).zero (lin K c n)))
    rw [lin_smul a c n, cst_mul]
    have z : (sqR K n).add (cst K (K.mul a (c n)) n) ((sqR K n).mul (sqR K n).zero (lin K c n)) = cst K (K.mul a (c n)) n := by
      let A := sqR K n; show A.add (cst K (K.mul a (c n)) n) (A.mul A.zero (lin K c n)) = cst K (K.mul a (c n)) n; lib_ring
    rw [z]

theorem mul0_zero (n : Nat) (f : Sq R n) : (sqR K n).mul f (sqR K n).zero = (sqR K n).zero := by
  let A := sqR K n; show A.mul f A.zero = A.zero; lib_ring

theorem zero_mul0 (n : Nat) (f : Sq R n) : (sqR K n).mul (sqR K n).zero f = (sqR K n).zero := by
  let A := sqR K n; show A.mul A.zero f = A.zero; lib_ring

/-- **Degree of a square-zero product.** -/
theorem degLe_mul0 : ∀ n (f g : Sq R n) d e, degLe K n f d → degLe K n g e → degLe K n ((sqR K n).mul f g) (d + e)
  | 0, _, _, _, _, _, _ => trivial
  | n + 1, f, g, 0, 0, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    have eq : g.2 = (sqR K n).zero := hg.2
    refine ⟨degLe_mul0 n f.1 g.1 0 0 hf.1 hg.1, ?_⟩
    show (sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1) = (sqR K n).zero
    rw [eb, eq, mul0_zero, zero_mul0, (sqR K n).zero_add]
  | n + 1, f, g, 0, e + 1, hf, hg => by
    have eb : f.2 = (sqR K n).zero := hf.2
    refine ⟨degLe_mul0 n f.1 g.1 0 (e + 1) hf.1 hg.1, ?_⟩
    show degLe K n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1)) (0 + e)
    rw [eb, zero_mul0]
    exact degLe_add K n _ _ _ (degLe_mul0 n f.1 g.2 0 e hf.1 hg.2) (degLe_zero K n _)
  | n + 1, f, g, d + 1, 0, hf, hg => by
    have eq : g.2 = (sqR K n).zero := hg.2
    refine ⟨degLe_mul0 n f.1 g.1 (d + 1) 0 hf.1 hg.1, ?_⟩
    show degLe K n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1)) (d + 0)
    rw [eq, mul0_zero]
    exact degLe_add K n _ _ _ (degLe_zero K n _) (degLe_mul0 n f.2 g.1 d 0 hf.2 hg.1)
  | n + 1, f, g, d + 1, e + 1, hf, hg => by
    refine ⟨degLe_mul0 n f.1 g.1 (d + 1) (e + 1) hf.1 hg.1, ?_⟩
    show degLe K n ((sqR K n).add ((sqR K n).mul f.1 g.2) ((sqR K n).mul f.2 g.1)) (d + 1 + e)
    have h2 := degLe_mul0 n f.2 g.1 d (e + 1) hf.2 hg.1
    have hs : d + 1 + e = d + (e + 1) := Nat.succ_add d e
    rw [hs]
    exact degLe_add K n _ _ _ (by rw [← hs]; exact degLe_mul0 n f.1 g.2 (d + 1) e hf.1 hg.2) h2

theorem Dx_deg0 : ∀ n x (f : Sq R n), degLe K n f 0 → Dx K n x f = (sqR K n).zero
  | 0, _, _, _ => rfl
  | n + 1, x, f, hf => by
    have e : f.2 = (sqR K n).zero := hf.2
    show cond (Nat.beq x n) (f.2, (sqR K n).zero) (Dx K n x f.1, Dx K n x f.2) = ((sqR K n).zero, (sqR K n).zero)
    cases Nat.beq x n
    · show (Dx K n x f.1, Dx K n x f.2) = _
      rw [Dx_deg0 n x f.1 hf.1, e, Dx_zero]
    · show (f.2, (sqR K n).zero) = _
      rw [e]

theorem degLe_Dx : ∀ n x (f : Sq R n) k, degLe K n f (k + 1) → degLe K n (Dx K n x f) k
  | 0, _, _, _, _ => trivial
  | n + 1, x, f, 0, hf => by
    show degLe K (n + 1) (cond (Nat.beq x n) (f.2, (sqR K n).zero) (Dx K n x f.1, Dx K n x f.2)) 0
    cases Nat.beq x n
    · exact ⟨degLe_Dx n x f.1 0 hf.1, Dx_deg0 K n x f.2 hf.2⟩
    · exact ⟨hf.2, rfl⟩
  | n + 1, x, f, k + 1, hf => by
    show degLe K (n + 1) (cond (Nat.beq x n) (f.2, (sqR K n).zero) (Dx K n x f.1, Dx K n x f.2)) (k + 1)
    cases Nat.beq x n
    · exact ⟨degLe_Dx n x f.1 (k + 1) hf.1, degLe_Dx n x f.2 k hf.2⟩
    · exact ⟨hf.2, degLe_zero K n k⟩

theorem degLe_Ex : ∀ n x (f : Sq R n) k, degLe K n f k → degLe K n (Ex K n x f) k
  | 0, _, _, _, _ => trivial
  | n + 1, x, f, 0, hf => by
    have e : f.2 = (sqR K n).zero := hf.2
    show degLe K (n + 1) (cond (Nat.beq x n) (f.1, (sqR K n).zero) (Ex K n x f.1, Ex K n x f.2)) 0
    cases Nat.beq x n
    · refine ⟨degLe_Ex n x f.1 0 hf.1, ?_⟩
      show Ex K n x f.2 = (sqR K n).zero
      rw [e, Ex_zero]
    · exact ⟨hf.1, rfl⟩
  | n + 1, x, f, k + 1, hf => by
    show degLe K (n + 1) (cond (Nat.beq x n) (f.1, (sqR K n).zero) (Ex K n x f.1, Ex K n x f.2)) (k + 1)
    cases Nat.beq x n
    · exact ⟨degLe_Ex n x f.1 (k + 1) hf.1, degLe_Ex n x f.2 k hf.2⟩
    · exact ⟨hf.1, degLe_zero K n k⟩

/-- A field with decidable zero test and characteristic 3. -/
structure Fld where
  dz : R → Bool
  hz : ∀ c, dz c = true → c = K.zero
  hnz : ∀ c, dz c = false → c ≠ K.zero
  inv : R → R
  hinv : ∀ c, dz c = false → K.mul (inv c) c = K.one
  three : K.add K.one (K.add K.one K.one) = K.zero

variable {K}

theorem Fld.dz_zero (F : Fld K) : F.dz K.zero = true := by
  cases h : F.dz K.zero
  · exact absurd rfl (F.hnz _ h)
  · rfl

theorem Fld.three' (F : Fld K) (a : R) : K.add a (K.add a a) = K.zero := by
  have e : K.add a (K.add a a) = K.mul a (K.add K.one (K.add K.one K.one)) := by lib_ring
  rw [e, F.three]; lib_ring

theorem Fld.dz_mul (F : Fld K) (a b : R) (ha : F.dz a = false) : F.dz (K.mul a b) = F.dz b := by
  cases hb : F.dz b
  · cases hab : F.dz (K.mul a b)
    · rfl
    · have z := F.hz _ hab
      have e : b = K.mul (K.mul (F.inv a) a) b := by rw [F.hinv a ha]; lib_ring
      have e2 : K.mul (K.mul (F.inv a) a) b = K.mul (F.inv a) (K.mul a b) := by lib_ring
      rw [e2, z] at e
      exact absurd (e.trans (by lib_ring)) (F.hnz b hb)
  · have z := F.hz b hb
    rw [z]
    have e : K.mul a K.zero = K.zero := by lib_ring
    rw [e]; exact F.dz_zero

/-- Number of i < n with c_i nonzero. -/
def scnt (dz : R → Bool) (c : Nat → R) : Nat → Nat
  | 0 => 0
  | n + 1 => scnt dz c n + cond (dz (c n)) 0 1

theorem scnt_congr (dz : R → Bool) (c d : Nat → R) : ∀ n, (∀ i, i < n → dz (c i) = dz (d i)) → scnt dz c n = scnt dz d n
  | 0, _ => rfl
  | n + 1, h => by
    show scnt dz c n + cond (dz (c n)) 0 1 = scnt dz d n + cond (dz (d n)) 0 1
    rw [scnt_congr dz c d n (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem scnt_pos (dz : R → Bool) (c : Nat → R) : ∀ n, 1 ≤ scnt dz c n → ∃ x, x < n ∧ dz (c x) = false
  | 0, h => absurd h (Nat.not_succ_le_zero 0)
  | n + 1, h => by
    have h' : 1 ≤ scnt dz c n + cond (dz (c n)) 0 1 := h
    cases hd : dz (c n)
    · exact ⟨n, Nat.lt_succ_self n, hd⟩
    · rw [hd] at h'
      obtain ⟨x, hx, hc⟩ := scnt_pos dz c n h'
      exact ⟨x, Nat.lt_succ_of_lt hx, hc⟩

theorem scnt_zeroAt (F : Fld K) (c : Nat → R) : ∀ n x, x < n → F.dz (c x) = false →
    scnt F.dz (zeroAt K c x) n + 1 = scnt F.dz c n
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, x, hx, hc => by
    show scnt F.dz (zeroAt K c x) n + cond (F.dz (cond (Nat.beq n x) K.zero (c n))) 0 1 + 1 = scnt F.dz c n + cond (F.dz (c n)) 0 1
    cases hb : Nat.beq x n
    · have hx' := lt_of_beq_false hx hb
      rw [beq_comm n x, hb, ← scnt_zeroAt F c n x hx' hc]
      show scnt F.dz (zeroAt K c x) n + cond (F.dz (c n)) 0 1 + 1 = scnt F.dz (zeroAt K c x) n + 1 + cond (F.dz (c n)) 0 1
      exact Nat.add_right_comm _ _ _
    · have e : x = n := Nat.eq_of_beq_eq_true hb
      subst e
      rw [beq_self']
      show scnt F.dz (zeroAt K c x) x + cond (F.dz K.zero) 0 1 + 1 = scnt F.dz c x + cond (F.dz (c x)) 0 1
      rw [F.dz_zero, hc]
      show scnt F.dz (zeroAt K c x) x + 1 = scnt F.dz c x + 1
      rw [scnt_congr F.dz _ c x (fun i hi => by
        show F.dz (cond (Nat.beq i x) K.zero (c i)) = F.dz (c i)
        rw [LibAccCube1.beq_lt i x hi]; rfl)]

theorem scnt_smul (F : Fld K) (a : R) (ha : F.dz a = false) (c : Nat → R) (n : Nat) :
    scnt F.dz (fun i => K.mul a (c i)) n = scnt F.dz c n :=
  scnt_congr F.dz _ _ n (fun i _ => F.dz_mul a (c i) ha)

end LibAccThm5Lin

#print axioms LibAccThm5Lin.beq_comm
#print axioms LibAccThm5Lin.lt_of_beq_false
#print axioms LibAccThm5Lin.zeroAt
#print axioms LibAccThm5Lin.lin_congr
#print axioms LibAccThm5Lin.cst_zero
#print axioms LibAccThm5Lin.Ex_cst
#print axioms LibAccThm5Lin.Dx_cst
#print axioms LibAccThm5Lin.Ex_lin
#print axioms LibAccThm5Lin.Dx_lin
#print axioms LibAccThm5Lin.Ex_var
#print axioms LibAccThm5Lin.Dx_var
#print axioms LibAccThm5Lin.three_sq
#print axioms LibAccThm5Lin.cst_mul
#print axioms LibAccThm5Lin.lin_smul
#print axioms LibAccThm5Lin.mul0_zero
#print axioms LibAccThm5Lin.zero_mul0
#print axioms LibAccThm5Lin.degLe_mul0
#print axioms LibAccThm5Lin.Dx_deg0
#print axioms LibAccThm5Lin.degLe_Dx
#print axioms LibAccThm5Lin.degLe_Ex
#print axioms LibAccThm5Lin.Fld
#print axioms LibAccThm5Lin.Fld.dz_zero
#print axioms LibAccThm5Lin.Fld.three'
#print axioms LibAccThm5Lin.Fld.dz_mul
#print axioms LibAccThm5Lin.scnt
#print axioms LibAccThm5Lin.scnt_congr
#print axioms LibAccThm5Lin.scnt_pos
#print axioms LibAccThm5Lin.scnt_zeroAt
#print axioms LibAccThm5Lin.scnt_smul
