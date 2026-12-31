/-
  lib/acc/AccW65Proof.lean — T46 shared library, P vs NP cell 5' (round 929g, W65 route (f), part 7). **Quadratic wire
  bound for XOR-of-MOD_6 circuits with any weights below 6.** cover: if Lf J n of the target is not 0 for
  J = Jb x y beta, some gate keeps St != 2 for some j < 3 (Lf_xs, sum_nz, gate6_zero). Summing over beta (cover_sum),
  over the cross pairs x < hh <= y < n and swapping the sums (main_gen, with AccW65Sum.gate_sum) gives
  hh (n - hh) <= 48 W for every circuit computing the target, W the number of wires. The half-parity AND has Lf != 0
  (AccPairJ.pand_nz), so W65pand holds (w65pand); the second count bit differs from it by two half terms that do not
  depend on y resp. x, whose Lf vanish (Lf_indep), so W65 holds too (w65, with hh = floor(n/2), C = 192). Lean 4 core
  only, proofs by hand, no axioms.
-/
import lib.acc.AccW65Sum
import lib.acc.AccM2M3And
import lib.acc.AccW65Stmt
namespace LibAccW65Proof
set_option autoImplicit false
open LibAccF4
open LibAccM3Lf (Lf Lf_congr Lf_xor)
open LibAccM6Lf (St gate6_zero)
open LibAccPairJ (pand_nz P1 P2 p1_lo p1_hi)
open LibAccSurvDP (bsum bsum_le bsum_one bsum_gsum Jb sv)
open LibAccW65Sum (gs_le gs_mulr gs_mull gs_swap gs_pos S gate_sum add_sub_l)
open LibAccM2M3And (Lf_xs sum_nz le_gsum)
open LibMod (md)
open LibAccMod2Affine (sw)
open LibAccSubXorTop (xsF b2f)
open LibAccSubXor (upd cntB bne)
open LibAccHashCnt (ind)
open LibAccDep2Sep (gsum gsum_congr)
open LibAccPandCoef (pandF cntS_free)
open LibAccFacetCount (cntS)
open LibAccW65Stmt (wiresM mixW W65pand W65)

theorem jb_x (x y : Nat) (β : Nat → Bool) : Jb x y β x = 0 := by
  show cond (Nat.beq x x || Nat.beq x y) 0 (cond (β x) 2 1) = 0
  rw [LibMod.beq_self]; rfl

theorem jb_y (x y : Nat) (β : Nat → Bool) : Jb x y β y = 0 := by
  show cond (Nat.beq y x || Nat.beq y y) 0 (cond (β y) 2 1) = 0
  rw [LibMod.beq_self, Bool.or_true]; rfl

theorem jb_o (x y : Nat) (β : Nat → Bool) (i : Nat) (hix : i ≠ x) (hiy : i ≠ y) : pw (Jb x y β i) ≠ .o := by
  show pw (cond (Nat.beq i x || Nat.beq i y) 0 (cond (β i) 2 1)) ≠ .o
  rw [bne i x hix, bne i y hiy]
  cases β i
  · exact fun h => F4.noConfusion h
  · exact fun h => F4.noConfusion h

theorem st2 (s : Nat) (h : (!Nat.beq s 2) = false) : s = 2 := by
  cases e : Nat.beq s 2
  · rw [e] at h; exact Bool.noConfusion h
  · exact Nat.eq_of_beq_eq_true e

theorem one_le3 (P : Nat → Bool) (h : P 0 = false → P 1 = false → P 2 = false → False) :
    1 ≤ gsum (fun j => ind (P j)) 3 := by
  show 1 ≤ 0 + ind (P 0) + ind (P 1) + ind (P 2)
  cases h0 : P 0 <;> cases h1 : P 1 <;> cases h2 : P 2
  · exact (h h0 h1 h2).elim
  all_goals decide

theorem cover (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (x y : Nat) (β : Nat → Bool) (hT : Lf (Jb x y β) n T ≠ .z) :
    1 ≤ gsum (fun g => gsum (fun j => ind (!Nat.beq (St (Jb x y β) (a g) j n) 2)) 3) r := by
  have e : Lf (Jb x y β) n (xsF (fun g y => h g (md 6 (sw (a g) y n))) r) = Lf (Jb x y β) n T := Lf_congr _ n _ _ hC
  rw [Lf_xs] at e
  obtain ⟨g, hg, hgz⟩ := sum_nz _ r (by rw [e]; exact hT)
  refine Nat.le_trans ?_ (le_gsum _ r g hg)
  refine one_le3 _ (fun h0 h1 h2 => hgz ?_)
  refine gate6_zero (Jb x y β) (h g) (a g) n (fun i _ => ha g i) (fun j hj => ?_)
  match j, hj with
  | 0, _ => exact st2 _ h0
  | 1, _ => exact st2 _ h1
  | 2, _ => exact st2 _ h2
  | k + 3, hk => exact absurd hk (Nat.not_lt_of_ge (Nat.le_add_left 3 k))

theorem cover_sum (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n : Nat)
    (ha : ∀ g i, a g i < 6) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (x y : Nat) (hT : ∀ β, Lf (Jb x y β) n T ≠ .z) :
    2 ^ n ≤ gsum (fun g => gsum (fun j => sv (a g) j x y n) 3) r := by
  rw [← bsum_one n]
  have e1 : bsum n (fun β => gsum (fun g => gsum (fun j => ind (!Nat.beq (St (Jb x y β) (a g) j n) 2)) 3) r)
      = gsum (fun g => gsum (fun j => sv (a g) j x y n) 3) r := by
    rw [bsum_gsum n (fun g β => gsum (fun j => ind (!Nat.beq (St (Jb x y β) (a g) j n) 2)) 3) r]
    exact gsum_congr _ _ r (fun g _ => bsum_gsum n (fun j β => ind (!Nat.beq (St (Jb x y β) (a g) j n) 2)) 3)
  rw [← e1]
  exact bsum_le n _ _ (fun β => cover T h a r n ha hC x y β (hT β))

theorem main_gen (T : (Nat → Bool) → Bool) (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n hh : Nat)
    (ha : ∀ g i, a g i < 6) (hhn : hh ≤ n) (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = T y)
    (hT : ∀ x y β, x < hh → hh ≤ y → y < n → Lf (Jb x y β) n T ≠ .z) :
    hh * (n - hh) ≤ 48 * wiresM a r n := by
  obtain ⟨m, hm⟩ := Nat.le.dest hhn
  have hnm : n - hh = m := by rw [← hm]; exact add_sub_l hh m
  rw [hnm]
  have cnt : gsum (fun x => gsum (fun k => 2 ^ n) m) hh = hh * m * 2 ^ n := by
    rw [gsum_congr _ (fun _ => m * 2 ^ n) hh (fun x _ => LibAccHashCnt.gsum_const (2 ^ n) m),
      LibAccHashCnt.gsum_const]
    generalize 2 ^ n = P; lib_nat
  have big : gsum (fun x => gsum (fun k => 2 ^ n) m) hh
      ≤ gsum (fun x => gsum (fun k => gsum (fun g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r) m) hh :=
    gs_le _ _ hh (fun x hx => gs_le _ _ m (fun k hk => cover_sum T h a r n ha hC x (hh + k)
      (fun β => hT x (hh + k) β hx (Nat.le_add_right hh k) (by rw [← hm]; exact Nat.add_lt_add_left hk hh))))
  have swp : gsum (fun x => gsum (fun k => gsum (fun g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r) m) hh
      = gsum (fun g => gsum (fun x => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) hh) r := by
    rw [gsum_congr _ (fun x => gsum (fun g => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) r) hh
      (fun x _ => gs_swap (fun k g => gsum (fun j => sv (a g) j x (hh + k) n) 3) r m)]
    exact gs_swap (fun x g => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) r hh
  have per : gsum (fun g => gsum (fun x => gsum (fun k => gsum (fun j => sv (a g) j x (hh + k) n) 3) m) hh) r
      ≤ gsum (fun g => 48 * S (a g) n * 2 ^ n) r :=
    gs_le _ _ r (fun g _ => by
      have q := gate_sum (a g) (ha g) hh n hhn
      rw [hnm] at q; exact q)
  have tot : gsum (fun g => 48 * S (a g) n * 2 ^ n) r = 48 * wiresM a r n * 2 ^ n := by
    rw [gs_mulr (fun g => 48 * S (a g) n) (2 ^ n) r, gs_mull (fun g => S (a g) n) 48 r]
    rfl
  have fin : hh * m * 2 ^ n ≤ 48 * wiresM a r n * 2 ^ n := by
    rw [← cnt, ← tot]
    exact Nat.le_trans big (Nat.le_trans (Nat.le_of_eq swp) per)
  have fin' : 2 ^ n * (hh * m) ≤ 2 ^ n * (48 * wiresM a r n) := by
    rw [Nat.mul_comm (2 ^ n), Nat.mul_comm (2 ^ n)]; exact fin
  exact Nat.le_of_mul_le_mul_left fin' (gs_pos n)

theorem w6 (a : Nat → Nat → Nat) (hm : mixW a) (g i : Nat) : a g i < 6 := by
  match hm g i with
  | .inl e => rw [e]; decide
  | .inr (.inl e) => rw [e]; decide
  | .inr (.inr (.inl e)) => rw [e]; decide
  | .inr (.inr (.inr (.inl e))) => rw [e]; decide
  | .inr (.inr (.inr (.inr e))) => rw [e]; decide

theorem pand_main (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n hh : Nat) (ha : ∀ g i, a g i < 6) (hhn : hh ≤ n)
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = pandF n hh y) :
    hh * (n - hh) ≤ 48 * wiresM a r n :=
  main_gen (pandF n hh) h a r n hh ha hhn hC (fun x y β hx hy hyn =>
    pand_nz (Jb x y β) n hh x y hx hy hyn (jb_x x y β) (jb_y x y β)
      (fun i _ hix hiy => jb_o x y β i hix hiy))

theorem w65pand : W65pand :=
  ⟨48, fun n hh r h a hm hhn hC => Nat.le_trans (pand_main h a r n hh (w6 a hm) hhn hC)
    (Nat.mul_le_mul_left 48 (Nat.le_add_left _ n))⟩

theorem Lf_indep (J : Nat → Nat) (p : Nat) (hJ : J p = 0) : ∀ m, p < m → ∀ f : (Nat → Bool) → Bool,
    (∀ z z', (∀ i, i ≠ p → z i = z' i) → f z = f z') → Lf J m f = .z
  | 0, hp, _, _ => absurd hp (Nat.not_lt_zero p)
  | m + 1, hp, f, hf => by
    show add (mul (pw (J m)) (Lf J m (fun z => f (upd z m false)))) (Lf J m (fun z => f (upd z m true))) = .z
    match Nat.lt_or_ge p m with
    | .inl hlt =>
      have g : ∀ b : Bool, Lf J m (fun z => f (upd z m b)) = .z := fun b =>
        Lf_indep J p hJ m hlt (fun z => f (upd z m b)) (fun z z' hz => hf _ _ (fun i hi => by
          show cond (Nat.beq i m) b (z i) = cond (Nat.beq i m) b (z' i)
          rw [hz i hi]))
      rw [g false, g true, mul_z]; rfl
    | .inr hge =>
      have e : p = m := Nat.le_antisymm (Nat.le_of_lt_succ hp) hge
      have hm0 : J m = 0 := e ▸ hJ
      rw [Lf_congr J m (fun z => f (upd z m false)) (fun z => f (upd z m true)) (fun z => hf _ _ (fun i hi => by
          show cond (Nat.beq i m) false (z i) = cond (Nat.beq i m) true (z i)
          rw [bne i m (fun ei => hi (ei.trans e.symm))]; rfl)), hm0]
      generalize Lf J m (fun z => f (upd z m true)) = X
      cases X <;> rfl

theorem b2_split (n hh : Nat) (z : Nat → Bool) :
    b2f (cntB z n) = xor (pandF n hh z) (xor (b2f (cntS (P1 hh) z n)) (b2f (cntS (P2 hh) z n))) := by
  show b2f (cntB z n) = xor (xor (xor (b2f (cntB z n)) (b2f (cntS (P1 hh) z n))) (b2f (cntS (P2 hh) z n)))
    (xor (b2f (cntS (P1 hh) z n)) (b2f (cntS (P2 hh) z n)))
  cases b2f (cntB z n) <;> cases b2f (cntS (P1 hh) z n) <;> cases b2f (cntS (P2 hh) z n) <;> rfl

theorem b2_nz (n hh x y : Nat) (β : Nat → Bool) (hx : x < hh) (hy : hh ≤ y) (hyn : y < n) :
    Lf (Jb x y β) n (fun z => b2f (cntB z n)) ≠ .z := by
  have hxn : x < n := Nat.lt_trans (Nat.lt_of_lt_of_le hx hy) hyn
  rw [Lf_congr _ n _ _ (fun z => b2_split n hh z), Lf_xor, Lf_xor]
  have u : Lf (Jb x y β) n (fun z => b2f (cntS (P1 hh) z n)) = .z :=
    Lf_indep _ y (jb_y x y β) n hyn _ (fun z z' hz => by rw [cntS_free (P1 hh) y (p1_hi hh y hy) z z' hz n])
  have v : Lf (Jb x y β) n (fun z => b2f (cntS (P2 hh) z n)) = .z := by
    have p2x : P2 hh x = false := show (!Nat.blt x hh) = false by
      rw [show Nat.blt x hh = true from p1_lo hh x hx]; rfl
    exact Lf_indep _ x (jb_x x y β) n hxn _ (fun z z' hz => by rw [cntS_free (P2 hh) x p2x z z' hz n])
  rw [u, v, add_z, add_z]
  exact pand_nz (Jb x y β) n hh x y hx hy hyn (jb_x x y β) (jb_y x y β) (fun i _ hix hiy => jb_o x y β i hix hiy)

theorem b2_main (h : Nat → Nat → Bool) (a : Nat → Nat → Nat) (r n hh : Nat) (ha : ∀ g i, a g i < 6) (hhn : hh ≤ n)
    (hC : ∀ y, xsF (fun g y => h g (md 6 (sw (a g) y n))) r y = b2f (cntB y n)) :
    hh * (n - hh) ≤ 48 * wiresM a r n :=
  main_gen (fun z => b2f (cntB z n)) h a r n hh ha hhn hC (fun x y β hx hy hyn => b2_nz n hh x y β hx hy hyn)

theorem halves : ∀ n, ∃ m, n = m + m ∨ n = m + m + 1
  | 0 => ⟨0, .inl rfl⟩
  | n + 1 => by
    obtain ⟨m, hm⟩ := halves n
    match hm with
    | .inl e => exact ⟨m, .inr (by rw [e])⟩
    | .inr e => exact ⟨m + 1, .inl (by rw [e]; lib_nat)⟩

theorem w65 : W65 := by
  refine ⟨192, fun n r h a hm hC => ?_⟩
  have ha := w6 a hm
  obtain ⟨m, hmn⟩ := halves n
  have hle : m ≤ n := by
    match hmn with
    | .inl e => rw [e]; exact Nat.le_add_right m m
    | .inr e => rw [e]; exact Nat.le_trans (Nat.le_add_right m m) (Nat.le_succ _)
  have b := b2_main h a r n m ha hle hC
  match hmn with
  | .inl e =>
    have s : n - m = m := by rw [e]; exact add_sub_l m m
    rw [s] at b
    have e2 : n * n = 4 * (m * m) := by rw [e]; lib_nat
    rw [e2]
    have q : 4 * (m * m) ≤ 4 * (48 * wiresM a r n) := Nat.mul_le_mul_left 4 b
    refine Nat.le_trans q ?_
    have e3 : 4 * (48 * wiresM a r n) = 192 * wiresM a r n := by generalize wiresM a r n = W; lib_nat
    rw [e3]
    exact Nat.mul_le_mul_left 192 (Nat.le_add_left _ n)
  | .inr e =>
    have s : n - m = m + 1 := by rw [e]; exact add_sub_l m (m + 1)
    rw [s] at b
    have e2 : n * n = 4 * (m * (m + 1)) + 1 := by rw [e]; lib_nat
    rw [e2]
    have q : 4 * (m * (m + 1)) + 1 ≤ 4 * (48 * wiresM a r n) + n :=
      Nat.add_le_add (Nat.mul_le_mul_left 4 b) (by rw [e]; exact Nat.le_add_left 1 _)
    refine Nat.le_trans q ?_
    have e3 : 192 * (n + wiresM a r n) = 4 * (48 * wiresM a r n) + n + 191 * n := by
      generalize wiresM a r n = W; lib_nat
    rw [e3]
    exact Nat.le_add_right _ _

end LibAccW65Proof

#print axioms LibAccW65Proof.jb_x
#print axioms LibAccW65Proof.jb_y
#print axioms LibAccW65Proof.jb_o
#print axioms LibAccW65Proof.st2
#print axioms LibAccW65Proof.one_le3
#print axioms LibAccW65Proof.cover
#print axioms LibAccW65Proof.cover_sum
#print axioms LibAccW65Proof.main_gen
#print axioms LibAccW65Proof.w6
#print axioms LibAccW65Proof.pand_main
#print axioms LibAccW65Proof.w65pand
#print axioms LibAccW65Proof.Lf_indep
#print axioms LibAccW65Proof.b2_split
#print axioms LibAccW65Proof.b2_nz
#print axioms LibAccW65Proof.b2_main
#print axioms LibAccW65Proof.halves
#print axioms LibAccW65Proof.w65
