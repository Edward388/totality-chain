/-
  T330 piece 2500. found/Pnp2500 -- W37 tool (cc), step 9: Sigma_3-SAT is not decided by small depth-2 MOD_6 formulas.
  Walls avoided: W47 (depth-2 MOD_6 computes IP with m + 1 gates; the projected target here is AND, Pnp2499), W48, W49.
  Depth-2 MOD_6 formulas over literals are closed under projections tau (each input becomes a constant or an input):
  a literal on a constant input becomes a constant and moves into the count k of its gate, a literal on an input p
  becomes a literal on p (prjL, cnt_prj). So a depth-2 MOD_6 formula (G, k0) that decides Sig3Lang on the input length
  of the AND template, projected through the template, computes AND_m (and_sig3), reads only the inputs below m
  (vg_prj), and is not larger (wt_prj, wt3_prj). By Pnp2498.dep2_mod6, 3^m <= 2^m (1 + wt G) or
  2^m <= (1 + wt3 G)^2 (sig3_mod6).
    * prjL, prjB, cnt_prjL, cnt_prj, gv_prj, sumL_prj, top6_prj, vl_prj, vg_prj, len_prjL, wt_prj, wt3_prj, allC_aC,
      allC_aT, sr_tA, and_shift, and_list, and_sig3, sig3_mod6.
  CIC dependence: none.
-/
import found.Pnp2498
import found.Pnp2499
import lib.Semi
namespace Found.Pnp2500
set_option autoImplicit false
open Found.Pnp2493 (nzB andB)
open Found.Pnp2496 (par m3 Lit lv cntL BG cnt gv wt)
open Found.Pnp2497 (VG3 wt3)
open Found.Pnp2498 (sumL top6 dep2_mod6)
open Found.Pnp2468 (VL)
open Found.Pnp2478 (tv)
open Found.Pnp2480 (SR AllSR AllL AllC)
open LibAccEwAF2 (asgB)
open LibAccBinCnf (TLit fill)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)

def prjL (τ : Nat -> Sum Bool Nat) : List Lit -> Prod (List Lit) Nat
  | [] => ([], 0)
  | l :: L => match τ l.2 with
    | Sum.inl c => ((prjL τ L).1, cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2)
    | Sum.inr p => ((l.1, p) :: (prjL τ L).1, (prjL τ L).2)

def prjB (τ : Nat -> Sum Bool Nat) (g : BG) : BG := ((prjL τ g.1).1, g.2 + (prjL τ g.1).2)

theorem cnt_prjL (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) :
    forall L : List Lit, (prjL τ L).2 + cntL x (prjL τ L).1 = cntL y L
  | [] => rfl
  | l :: L => by
    have ih := cnt_prjL τ x y hy L
    have hl : lv y l = cond l.1 (tv (asgB x) (τ l.2)) (!(tv (asgB x) (τ l.2))) := by
      show cond l.1 (asgB y l.2) (!(asgB y l.2)) = _; rw [hy]
    show _ = cond (lv y l) (cntL y L + 1) (cntL y L)
    rw [hl]
    show (match τ l.2 with
      | Sum.inl c => ((prjL τ L).1, cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2)
      | Sum.inr p => ((l.1, p) :: (prjL τ L).1, (prjL τ L).2)).2 + cntL x (match τ l.2 with
      | Sum.inl c => ((prjL τ L).1, cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2)
      | Sum.inr p => ((l.1, p) :: (prjL τ L).1, (prjL τ L).2)).1 = _
    cases τ l.2 with
    | inl c =>
      show cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2 + cntL x (prjL τ L).1 =
        cond (cond l.1 c (!c)) (cntL y L + 1) (cntL y L)
      rw [← ih]
      cases cond l.1 c (!c) with
      | true =>
        show (prjL τ L).2 + 1 + cntL x (prjL τ L).1 = (prjL τ L).2 + cntL x (prjL τ L).1 + 1
        generalize (prjL τ L).2 = a; generalize cntL x (prjL τ L).1 = b; lib_nat
      | false => rfl
    | inr p =>
      show (prjL τ L).2 + cond (lv x (l.1, p)) (cntL x (prjL τ L).1 + 1) (cntL x (prjL τ L).1) =
        cond (cond l.1 (asgB x p) (!(asgB x p))) (cntL y L + 1) (cntL y L)
      rw [← ih]
      show (prjL τ L).2 + cond (cond l.1 (asgB x p) (!(asgB x p))) (cntL x (prjL τ L).1 + 1) (cntL x (prjL τ L).1) = _
      cases cond l.1 (asgB x p) (!(asgB x p)) <;> rfl

theorem cnt_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) (g : BG) :
    cnt (prjB τ g) x = cnt g y := by
  show g.2 + (prjL τ g.1).2 + cntL x (prjL τ g.1).1 = g.2 + cntL y g.1
  rw [← cnt_prjL τ x y hy g.1]
  generalize g.2 = a; generalize (prjL τ g.1).2 = b; generalize cntL x (prjL τ g.1).1 = c; lib_nat

theorem gv_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) (g : BG) :
    gv (prjB τ g) x = gv g y := by
  show (par (cnt (prjB τ g) x) || nzB (m3 (cnt (prjB τ g) x))) = (par (cnt g y) || nzB (m3 (cnt g y)))
  rw [cnt_prj τ x y hy]

theorem sumL_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i)) :
    forall G : List BG, sumL x (G.map (prjB τ)) = sumL y G
  | [] => rfl
  | g :: G => by
    show cond (gv (prjB τ g) x) (sumL x (G.map (prjB τ)) + 1) (sumL x (G.map (prjB τ))) =
      cond (gv g y) (sumL y G + 1) (sumL y G)
    rw [gv_prj τ x y hy, sumL_prj τ x y hy G]

theorem top6_prj (τ : Nat -> Sum Bool Nat) (x y : List Bool) (hy : forall i, asgB y i = tv (asgB x) (τ i))
    (G : List BG) (k0 : Nat) : top6 (G.map (prjB τ)) k0 x = top6 G k0 y := by
  show (par (k0 + sumL x (G.map (prjB τ))) || nzB (m3 (k0 + sumL x (G.map (prjB τ))))) =
    (par (k0 + sumL y G) || nzB (m3 (k0 + sumL y G)))
  rw [sumL_prj τ x y hy]

theorem vl_prj (m : Nat) (τ : Nat -> Sum Bool Nat) (hτ : forall i, SR m (τ i)) :
    forall L : List Lit, VL m (prjL τ L).1
  | [] => True.intro
  | l :: L => by
    have ih := vl_prj m τ hτ L
    have hs := hτ l.2
    show VL m (match τ l.2 with
      | Sum.inl c => ((prjL τ L).1, cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2)
      | Sum.inr p => ((l.1, p) :: (prjL τ L).1, (prjL τ L).2)).1
    revert hs
    cases τ l.2 with
    | inl c => intro _; exact ih
    | inr p => intro hp; exact ⟨hp, ih⟩

theorem vg_prj (m : Nat) (τ : Nat -> Sum Bool Nat) (hτ : forall i, SR m (τ i)) :
    forall G : List BG, VG3 m (G.map (prjB τ))
  | [] => True.intro
  | g :: G => ⟨vl_prj m τ hτ g.1, vg_prj m τ hτ G⟩

theorem len_prjL (τ : Nat -> Sum Bool Nat) : forall L : List Lit, (prjL τ L).1.length <= L.length
  | [] => Nat.le_refl 0
  | l :: L => by
    have ih := len_prjL τ L
    show (match τ l.2 with
      | Sum.inl c => ((prjL τ L).1, cond (cond l.1 c (!c)) ((prjL τ L).2 + 1) (prjL τ L).2)
      | Sum.inr p => ((l.1, p) :: (prjL τ L).1, (prjL τ L).2)).1.length <= L.length + 1
    cases τ l.2 with
    | inl c => exact Nat.le_trans ih (Nat.le_succ _)
    | inr p => exact Nat.succ_le_succ ih

theorem wt_prj (τ : Nat -> Sum Bool Nat) : forall G : List BG, wt (G.map (prjB τ)) <= wt G
  | [] => Nat.le_refl 0
  | g :: G => Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 9 (len_prjL τ g.1)) 5) (wt_prj τ G)

theorem wt3_prj (τ : Nat -> Sum Bool Nat) : forall G : List BG, wt3 (G.map (prjB τ)) <= wt3 G
  | [] => Nat.le_refl 0
  | g :: G => by
    have h1 : 1 + 2 * (prjL τ g.1).1.length <= 1 + 2 * g.1.length :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 2 (len_prjL τ g.1)) 1
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (Nat.mul_le_mul h1 h1)) 2) (wt3_prj τ G)

theorem allC_aC (m : Nat) : forall k p : Nat, p + k <= m -> AllC m (Found.Pnp2499.aC p k)
  | 0, _, _ => True.intro
  | k + 1, p, h => by
    have hp : p < m := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right p k)) h
    have h' : p + 1 + k <= m := by
      have e : p + 1 + k = p + (k + 1) := by lib_nat
      rw [e]; exact h
    exact ⟨⟨hp, True.intro⟩, allC_aC m k (p + 1) h'⟩

theorem allC_aT (m : Nat) : AllC m (Found.Pnp2499.aT m) :=
  ⟨⟨True.intro, True.intro⟩, allC_aC m m 0 (by rw [Nat.zero_add]; exact Nat.le_refl m)⟩

theorem sr_tA (m W : Nat) : AllSR m (Found.Pnp2499.tA m W) :=
  Found.Pnp2480.sr_app _ _ _ (Found.Pnp2480.sr_cst _ _)
    (Found.Pnp2480.sr_tCnf _ W _ (Found.Pnp2480.allC_sh _ _ (allC_aT m)))

theorem and_shift (b : Bool) (u : List Bool) : forall (k p : Nat),
    Found.Pnp2499.andN (asgB (b :: u)) (p + 1) k = Found.Pnp2499.andN (asgB u) p k
  | 0, _ => rfl
  | k + 1, p => by
    show (asgB u p && Found.Pnp2499.andN (asgB (b :: u)) (p + 1 + 1) k) = (asgB u p && Found.Pnp2499.andN (asgB u) (p + 1) k)
    rw [and_shift b u k (p + 1)]

theorem and_list : forall x : List Bool, Found.Pnp2499.andN (asgB x) 0 x.length = andB x
  | [] => rfl
  | c :: x => by
    show (c && Found.Pnp2499.andN (asgB (c :: x)) (0 + 1) x.length) = (c && andB x)
    rw [and_shift c x x.length 0, and_list x]

/-- **A depth-2 MOD_6 decider of Sig3Lang, projected through the AND template, computes AND_m.** -/
theorem and_sig3 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BG) (k0 : Nat)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> top6 G k0 y = L y)
    (x : List Bool) (hx : x.length = m) :
    top6 (G.map (prjB (LibAccSatLb.getT (Found.Pnp2499.tA m W)))) k0 x = andB x := by
  rw [top6_prj _ x (fill (asgB x) (Found.Pnp2499.tA m W)) (fun i => Found.Pnp2480.tv_fill _ _ i),
    hd (fill (asgB x) (Found.Pnp2499.tA m W)) (LibAccNechCount.len_map _ _), Found.Pnp2499.fill_tA]
  have sp := Found.Pnp2499.sig3_and (asgB x) m W hW
  have ha : Found.Pnp2499.andN (asgB x) 0 m = andB x := by rw [← hx]; exact and_list x
  rw [ha] at sp
  cases e : andB x with
  | true => exact (hL _).2 (sp.2 e)
  | false =>
    cases hl : L (encSig3 W (shiftF (Found.Pnp2464.fC (asgB x) (Found.Pnp2499.aT m)))) with
    | false => rfl
    | true =>
      have q := sp.1 ((hL _).1 hl)
      rw [e] at q
      exact Bool.noConfusion q

/-- **Sigma_3-SAT against depth-2 MOD_6 formulas**: 3^m <= 2^m (1 + wt G) or 2^m <= (1 + wt3 G)^2. -/
theorem sig3_mod6 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List BG) (k0 : Nat)
    (hd : forall y : List Bool, y.length = (Found.Pnp2499.tA m W).length -> top6 G k0 y = L y) :
    3 ^ m <= 2 ^ m * (1 + wt G) \/ 2 ^ m <= (1 + wt3 G) * (1 + wt3 G) := by
  have hτ : forall i, SR m (LibAccSatLb.getT (Found.Pnp2499.tA m W) i) :=
    fun i => Found.Pnp2480.sr_get m _ i (sr_tA m W)
  cases dep2_mod6 m _ k0 (vg_prj m _ hτ G) (and_sig3 L hL m W hW G k0 hd) with
  | inl h => exact Or.inl (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.add_le_add_left (wt_prj _ G) 1)))
  | inr h =>
    have w := Nat.add_le_add_left (wt3_prj (LibAccSatLb.getT (Found.Pnp2499.tA m W)) G) 1
    exact Or.inr (Nat.le_trans h (Nat.mul_le_mul w w))

end Found.Pnp2500

#print axioms Found.Pnp2500.cnt_prjL
#print axioms Found.Pnp2500.cnt_prj
#print axioms Found.Pnp2500.gv_prj
#print axioms Found.Pnp2500.sumL_prj
#print axioms Found.Pnp2500.top6_prj
#print axioms Found.Pnp2500.vl_prj
#print axioms Found.Pnp2500.vg_prj
#print axioms Found.Pnp2500.len_prjL
#print axioms Found.Pnp2500.wt_prj
#print axioms Found.Pnp2500.wt3_prj
#print axioms Found.Pnp2500.allC_aC
#print axioms Found.Pnp2500.allC_aT
#print axioms Found.Pnp2500.sr_tA
#print axioms Found.Pnp2500.and_shift
#print axioms Found.Pnp2500.and_list
#print axioms Found.Pnp2500.and_sig3
#print axioms Found.Pnp2500.sig3_mod6
