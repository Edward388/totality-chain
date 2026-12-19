/-
  lib/SU2LevelRing.lean — T46 shared library: the level-k fusion coefficients fus k i j n (lib/SU2LevelCG) form a
  commutative associative ring with unit 0, and they are the structure constants of the characters when chi_(k+1) = 0.
    uniq         two solutions of the neighbour identity on the strip that agree at h = 0 agree
    cg_comm, cg_swap       cg i j n = cg j i n = cg i n j
    fus_comm, fus_swap     the same for fus
    fus_unit     i, n ≤ k  ->  fus k i 0 n = [i = n]
    fus_assoc    i, j, h, n ≤ k  ->  Σ_(l≤k) fus i j l fus l h n = Σ_(l≤k) fus j h l fus i l n
    chi_fus      chi_(k+1)(t, 1) = 0, i, j ≤ k  ->  chi_i chi_j = Σ_(n≤k) fus k i j n chi_n   (commutative ring)
    ring_check   spot checks
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.SU2LevelCG

namespace LibSU2LevelRing
open DetChain LibRing LibSU2Char LibSU2SMatrix
open LibSU2Walks LibSU2WalkImages LibSU2BfConv LibSU2PathCK LibSU2PathSym LibSU2LevelRefl LibSU2LevelMoments
  LibSU2LevelStart LibSU2LevelSym LibSU2LevelCG

/-- **Uniqueness on the strip.** -/
theorem uniq (k : Nat) (f g : Nat → Nat → Nat)
    (wf : ∀ h n, h ≤ k → n ≤ k → gs (fun h' => f h' n) h = gs (f h) n)
    (wg : ∀ h n, h ≤ k → n ≤ k → gs (fun h' => g h' n) h = gs (g h) n)
    (tf : ∀ h, f h (k + 1) = 0) (tg : ∀ h, g h (k + 1) = 0) (e0 : ∀ n, n ≤ k → f 0 n = g 0 n) :
    ∀ h, h ≤ k → (∀ n, n ≤ k + 1 → f h n = g h n) ∧ (∀ n, n ≤ k + 1 → f (h + 1) n = g (h + 1) n) := by
  have up : ∀ (a : Nat), (∀ n, n ≤ k → f a n = g a n) → ∀ n, n ≤ k + 1 → f a n = g a n := fun a H n hn => by
    match Nat.lt_or_ge n (k + 1) with
    | Or.inl h => exact H n (Nat.le_of_lt_succ h)
    | Or.inr h => rw [Nat.le_antisymm hn h, tf, tg]
  intro h
  induction h with
  | zero =>
    intro _
    have z := up 0 e0
    refine ⟨z, up 1 (fun n hn => ?_)⟩
    have a : f 1 n = gs (f 0) n := wf 0 n (Nat.zero_le k) hn
    have b : g 1 n = gs (g 0) n := wg 0 n (Nat.zero_le k) hn
    rw [a, b]; exact gs_congr_le _ _ n (fun x hx => z x (Nat.le_trans hx (Nat.succ_le_succ hn)))
  | succ h ih =>
    intro hh
    have i := ih (Nat.le_of_succ_le hh)
    refine ⟨i.2, up (h + 2) (fun n hn => ?_)⟩
    have a : f h n + f (h + 2) n = gs (f (h + 1)) n := wf (h + 1) n hh hn
    have b : g h n + g (h + 2) n = gs (g (h + 1)) n := wg (h + 1) n hh hn
    have c : gs (f (h + 1)) n = gs (g (h + 1)) n :=
      gs_congr_le _ _ n (fun x hx => i.2 x (Nat.le_trans hx (Nat.succ_le_succ hn)))
    rw [i.1 n (Nat.le_succ_of_le hn)] at a
    exact add_cancel_l (g h n) _ _ (a.trans (c.trans b.symm))

/-- **cg i j n = cg j i n.** -/
theorem cg_comm : ∀ i j n, cg i j n = cg j i n
  | 0, j, n => (cg_0 j n).symm
  | i + 1, 0, n => rfl
  | i + 1, j + 1, n => by rw [cg_s, cg_s, cg_comm i j n, Nat.add_comm i j]

/-- **cg i j n = cg i n j.** -/
theorem cg_swap (i : Nat) : ∀ j, (∀ n, cg i j n = cg i n j) ∧ (∀ n, cg i (j + 1) n = cg i n (j + 1))
  | 0 => by
    have z : ∀ n, cg i 0 n = cg i n 0 := fun n => by
      match i with
      | 0 => exact dl_symm 0 n
      | a + 1 =>
        match n with
        | 0 => rfl
        | b + 1 =>
          show dl a b = cg a b 0 + 0
          rw [Nat.add_zero]
          exact (sub0 a b)
    refine ⟨z, fun n => ?_⟩
    have a : cg i 1 n = gs (cg i 0) n := cg_wave i 0 n
    have b : gs (fun n' => cg i n' 0) n = cg i n 1 := cg_wave i n 0
    rw [a, ← b]; exact gs_congr _ _ z n
  | j + 1 => by
    have h := cg_swap i j
    refine ⟨h.2, fun n => ?_⟩
    have a : cg i j n + cg i (j + 2) n = gs (cg i (j + 1)) n := cg_wave i (j + 1) n
    have b : gs (fun n' => cg i n' (j + 1)) n = cg i n j + cg i n (j + 2) := cg_wave i n (j + 1)
    rw [gs_congr _ _ h.2 n, b, h.1 n] at a
    exact add_cancel_l (cg i n j) _ _ a
where
  sub0 : ∀ a b, dl a b = cg a b 0
    | 0, b => dl_symm 0 b
    | _ + 1, 0 => rfl
    | a + 1, b + 1 => by show dl a b = cg a b 0 + 0; rw [Nat.add_zero]; exact sub0 a b

theorem fus_comm (k i j n : Nat) : fus k i j n = fus k j i n := by
  unfold fus; rw [cg_comm, Nat.add_comm i j]

theorem fus_swap (k i j n : Nat) : fus k i j n = fus k i n j := by
  unfold fus; rw [(cg_swap i j).1 n, Nat.add_right_comm i j n]

/-- **chi_0 is the unit.** -/
theorem fus_unit (k i n : Nat) (hi : i ≤ k) (hn : n ≤ k) : fus k i 0 n = dl i n := by
  rw [fus_in k i 0 n (Nat.add_le_add hi hn), cg_0]

/-- **Associativity of the level-k fusion rules.** -/
theorem fus_assoc (k i j h n : Nat) (hi : i ≤ k) (hj : j ≤ k) (hh : h ≤ k) (hn : n ≤ k) :
    sN (fun l => fus k i j l * fus k l h n) (k + 1) = sN (fun l => fus k j h l * fus k i l n) (k + 1) := by
  refine (uniq k (fun h n => sN (fun l => fus k i j l * fus k l h n) (k + 1))
    (fun h n => sN (fun l => fus k j h l * fus k i l n) (k + 1)) ?_ ?_ ?_ ?_ ?_ h hh).1 n (Nat.le_succ_of_le hn)
  · intro h n hh hn
    rw [gs_sN (fun l h' => fus k i j l * fus k l h' n) h (k + 1), gs_sN (fun l n' => fus k i j l * fus k l h n') n (k + 1)]
    exact sN_congr_lt _ _ _ (fun l hl => by
      rw [gs_mul (fus k i j l) (fun h' => fus k l h' n) h, gs_mul (fus k i j l) (fus k l h) n,
        fus_wave k l (Nat.le_of_lt_succ hl) h n hh hn])
  · intro h n hh hn
    have c1 : ∀ l, gs (fun h' => fus k j h' l * fus k i l n) h = fus k i l n * gs (fun h' => fus k j h' l) h := fun l => by
      rw [← gs_mul]; exact gs_congr _ _ (fun _ => Nat.mul_comm _ _) h
    rw [gs_sN (fun l h' => fus k j h' l * fus k i l n) h (k + 1), gs_sN (fun l n' => fus k j h l * fus k i l n') n (k + 1),
      sN_congr_lt _ (fun l => gs (fus k j h) l * fus k i l n) (k + 1) (fun l hl => by
        rw [c1, fus_wave k j hj h l hh (Nat.le_of_lt_succ hl), Nat.mul_comm]),
      ← adjoint (fus k j h) (fun l => fus k i l n) k (fus_wall_n k j h) (fus_wall_j k i n)]
    exact sN_congr_lt _ _ _ (fun l hl => by
      rw [gs_mul (fus k j h l) (fus k i l) n, fus_wave k i hi l n (Nat.le_of_lt_succ hl) hn])
  · intro h
    exact sN_zero _ _ (fun l _ => by show fus k i j l * fus k l h (k + 1) = 0; rw [fus_wall_n]; rfl)
  · intro h
    exact sN_zero _ _ (fun l _ => by show fus k j h l * fus k i l (k + 1) = 0; rw [fus_wall_n]; rfl)
  · intro n hn
    show sN (fun l => fus k i j l * fus k l 0 n) (k + 1) = sN (fun l => fus k j 0 l * fus k i l n) (k + 1)
    rw [sN_congr_lt _ (fun l => fus k i j l * dl l n) (k + 1) (fun l hl => by rw [fus_unit k l n (Nat.le_of_lt_succ hl) hn]),
      sN_congr_lt (fun l => fus k j 0 l * fus k i l n) (fun l => fus k i l n * dl l j) (k + 1) (fun l hl => by
        rw [fus_unit k j l hj (Nat.le_of_lt_succ hl), dl_symm, Nat.mul_comm]),
      (sum_delta (fun l => fus k i j l) n k).1 hn, (sum_delta (fun l => fus k i l n) j k).1 hj]

section
variable {R : Type} (K : CRing R) (t : R)

/-- Σ_(n≤k) fus k i j n chi_n. -/
def Tf (k i j : Nat) : R := sS K (fun n => K.mul (castN K (fus k i j n)) (chi K t K.one n)) (k + 1)

theorem wp_cast (f : Nat → Nat) : ∀ n, wp K (fun n => castN K (f n)) n = castN K (gs f n)
  | 0 => rfl
  | n + 1 => by show _ = castN K (f n + f (n + 2)); rw [cadd]; rfl

/-- **Multiplication by t acts by neighbours of j.** -/
theorem Tf_step (k i : Nat) (hi : i ≤ k) (hz : chi K t K.one (k + 1) = K.zero) (j : Nat) (hj : j ≤ k) :
    K.mul t (Tf K t k i j)
      = sS K (fun n => K.mul (castN K (gs (fun j' => fus k i j' n) j)) (chi K t K.one n)) (k + 1) := by
  have s := shift_sum K t (fun n => castN K (fus k i j n)) k
  rw [hz, fus_wall_n k i j, sS_congr_lt K (fun n => K.mul (wp K (fun n => castN K (fus k i j n)) n) (chi K t K.one n))
    (fun n => K.mul (castN K (gs (fun j' => fus k i j' n) j)) (chi K t K.one n)) (k + 1)
    (fun n hn => by rw [wp_cast K (fus k i j), fus_wave k i hi j n hj (Nat.le_of_lt_succ hn)])] at s
  unfold Tf
  rw [s]
  generalize sS K (fun n => K.mul (castN K (gs (fun j' => fus k i j' n) j)) (chi K t K.one n)) (k + 1) = S
  generalize castN K (fus k i j k) = a; generalize chi K t K.one k = c
  show K.add (K.add S (K.mul a K.zero)) (K.neg (K.mul K.zero c)) = S
  lib_ring

theorem Tf_zero (k i : Nat) (hi : i ≤ k) : Tf K t k i 0 = chi K t K.one i := by
  unfold Tf
  rw [sS_congr_lt K _ (fun n => K.mul (castN K (dl i n)) (chi K t K.one n)) (k + 1)
    (fun n hn => by rw [fus_unit k i n hi (Nat.le_of_lt_succ hn)])]
  exact (delta_sum K i (fun n => chi K t K.one n) (k + 1)).1 (Nat.lt_succ_of_le hi)

theorem Tf_rec (k i : Nat) (hi : i ≤ k) (hz : chi K t K.one (k + 1) = K.zero) (j : Nat) (hj : j + 1 ≤ k) :
    K.mul t (Tf K t k i (j + 1)) = K.add (Tf K t k i j) (Tf K t k i (j + 2)) := by
  rw [Tf_step K t k i hi hz (j + 1) hj]
  unfold Tf
  rw [← sS_add]
  exact sS_congr K _ _ (fun n => by
    show K.mul (castN K (fus k i j n + fus k i (j + 2) n)) (chi K t K.one n) = _
    rw [cadd]; generalize castN K (fus k i j n) = a; generalize castN K (fus k i (j + 2) n) = b
    generalize chi K t K.one n = c; lib_ring) (k + 1)

/-- **The characters multiply by the level-k fusion rules.** -/
theorem chi_fus (k i : Nat) (hi : i ≤ k) (hz : chi K t K.one (k + 1) = K.zero) : ∀ j, j ≤ k →
    K.mul (chi K t K.one i) (chi K t K.one j) = Tf K t k i j ∧ K.mul (chi K t K.one i) (chi K t K.one (j + 1)) = Tf K t k i (j + 1)
  | 0, _ => by
    refine ⟨?_, ?_⟩
    · rw [Tf_zero K t k i hi, chi_zero]; generalize chi K t K.one i = a; lib_ring
    · have e : K.mul t (Tf K t k i 0) = Tf K t k i 1 := Tf_step K t k i hi hz 0 (Nat.zero_le k)
      rw [← e, Tf_zero K t k i hi]
      show K.mul _ (chi K t K.one 1) = _
      rw [chi1]; generalize chi K t K.one i = a; lib_ring
  | j + 1, hj => by
    have ih := chi_fus k i hi hz j (Nat.le_of_succ_le hj)
    refine ⟨ih.2, ?_⟩
    have r := Tf_rec K t k i hi hz j hj
    show K.mul _ (chi K t K.one (j + 2)) = Tf K t k i (j + 2)
    rw [← ih.1, ← ih.2] at r
    rw [rec1']
    generalize chi K t K.one i = a at r ⊢; generalize chi K t K.one j = b at r ⊢
    generalize chi K t K.one (j + 1) = c at r ⊢; generalize Tf K t k i (j + 2) = d at r ⊢
    have e : K.mul a (K.add (K.mul t c) (K.neg b)) = K.add (K.mul t (K.mul a c)) (K.neg (K.mul a b)) := by lib_ring
    rw [e, r]; lib_ring

end

/-- **Spot checks of associativity at k = 3 (Fibonacci).** -/
theorem ring_check : sN (fun l => fus 3 2 2 l * fus 3 l 2 2) 4 = 2 ∧ sN (fun l => fus 3 2 2 l * fus 3 2 l 2) 4 = 2 ∧
    fus 3 1 2 3 = fus 3 3 1 2 := by decide

end LibSU2LevelRing

#print axioms LibSU2LevelRing.uniq
#print axioms LibSU2LevelRing.cg_comm
#print axioms LibSU2LevelRing.cg_swap
#print axioms LibSU2LevelRing.fus_comm
#print axioms LibSU2LevelRing.fus_swap
#print axioms LibSU2LevelRing.fus_unit
#print axioms LibSU2LevelRing.fus_assoc
#print axioms LibSU2LevelRing.wp_cast
#print axioms LibSU2LevelRing.Tf_step
#print axioms LibSU2LevelRing.Tf_zero
#print axioms LibSU2LevelRing.Tf_rec
#print axioms LibSU2LevelRing.chi_fus
#print axioms LibSU2LevelRing.ring_check
