/-
  ym/NumSys — T45, CL1-b3 (Band0, region of BandP, step 47m-15z): the modes of ym/AddRing as numbered vectors.
    Nu       the places under a sum are numbered 0, …, V − 1
    nu_ps, nu_p, nu_d   the places of a ring, of its product with other places, and two copies side by side are numbered (without division)
    P, Rl, Or, Co   **an orthogonal system T gives the vectors u_k(y) = (T δ_y)(k) with the weights 1 / λ, which satisfy the three relations assumed in ym/ModeSum**
    nums     for a form with modes (ym/AddRing.Cs) the numbered form and the potential of the modes differ by at most ε |g|² on both sides, which are the
             hypotheses A1, A2 of ym/BoxPiv
  Rational numbers.  Lean 4 core only, no axioms.
-/
import ym.AddRing
import ym.PivCat

namespace NumSys

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open OrthSys HalfOb RingForm RingMode AddRing
open PivFun (su)
open ModeSum (su_ext su_add su_mul su_zero am pot)
open BoxPiv (pick pick_t pick_f su_spl)

/-! ## numberings -/

def Nm' {X : Type} (s : (X → Q) → Q) (V : Nat) (κ : Nat → X) (κ' : X → Nat) : Prop :=
  (∀ x, κ' x < V) ∧ (∀ x, κ (κ' x) = x) ∧ (∀ i, i < V → κ' (κ i) = i) ∧ ∀ f : X → Q, s f = su V (fun i => f (κ i))

def Nu {X : Type} (s : (X → Q) → Q) (V : Nat) : Prop := ∃ (κ : Nat → X) (κ' : X → Nat), Nm' s V κ κ'

theorem nu_u : Nu (ps 0) 1 := ⟨fun _ => (), fun _ => 0, fun _ => Nat.lt_succ_self 0, fun _ => rfl,
  fun i h => (Nat.le_antisymm (Nat.le_of_lt_succ h) (Nat.zero_le i)).symm, fun f => by
    show f () = ratR.add (f ()) ratR.zero
    lib_ring⟩

/-- a renaming -/
theorem nu_e {X Z : Type} {s : (X → Q) → Q} {t : (Z → Q) → Q} {V : Nat} (e : X → Z) (e' : Z → X) (a : ∀ z, e (e' z) = z) (b : ∀ x, e' (e x) = x) (h : ∀ f : Z → Q, t f = s (fun x => f (e x)))
    (n : Nu s V) : Nu t V := by
  obtain ⟨κ, κ', h1, h2, h3, h4⟩ := n
  refine ⟨fun i => e (κ i), fun z => κ' (e' z), fun z => h1 _, fun z => ?_, fun i hi => ?_, fun f => (h f).trans (h4 _)⟩
  · exact (congrArg e (h2 _)).trans (a z)
  · exact (congrArg κ' (b _)).trans (h3 i hi)

theorem nu_d {X Y : Type} {s : (X → Q) → Q} {t : (Y → Q) → Q} {V M : Nat} (n : Nu s V) (n' : Nu t M) : Nu (sd s t) (V + M) := by
  obtain ⟨κ, κ', h1, h2, h3, h4⟩ := n
  obtain ⟨ν, ν', k1, k2, k3, k4⟩ := n'
  have lo : ∀ i, i < V → pick (Sum.inl (κ i)) (Sum.inr (ν (i - V))) (Nat.decLt i V) = (Sum.inl (κ i) : Sum X Y) := fun i hi => pick_t _ _ hi _
  have hi' : ∀ i, pick (Sum.inl (κ (V + i))) (Sum.inr (ν (V + i - V))) (Nat.decLt (V + i) V) = (Sum.inr (ν i) : Sum X Y) := fun i => by
    rw [pick_f _ _ (Nat.not_lt_of_ge (Nat.le_add_right V i)), PivCat.sb_ad]
  refine ⟨fun i => pick (Sum.inl (κ i)) (Sum.inr (ν (i - V))) (Nat.decLt i V), fun z => Sum.casesOn z κ' (fun y => V + ν' y), fun z => ?_, fun z => ?_, fun i hi => ?_, fun f => ?_⟩
  · cases z with
    | inl x => exact Nat.lt_of_lt_of_le (h1 x) (Nat.le_add_right V M)
    | inr y => exact Nat.add_lt_add_left (k1 y) V
  · cases z with
    | inl x => exact (lo _ (h1 x)).trans (congrArg Sum.inl (h2 x))
    | inr y => exact (hi' _).trans (congrArg Sum.inr (k2 y))
  · cases Nat.lt_or_ge i V with
    | inl l =>
      dsimp only
      rw [lo i l]
      exact h3 i l
    | inr l =>
      have e : V + (i - V) = i := LibNatSub.add_sub_of_le l
      generalize i - V = k at e
      subst e
      dsimp only
      rw [hi' k]
      show V + ν' (ν k) = V + k
      rw [k3 k (Nat.lt_of_add_lt_add_left hi)]
  · rw [su_spl, ratR.add_comm]
    refine congr (congrArg ratR.add ?_) ?_
    · exact (h4 _).trans (su_ext V _ _ (fun i hi => congrArg f (lo i hi).symm))
    · exact (k4 _).trans (su_ext M _ _ (fun i _ => congrArg f (hi' i).symm))

/-- the number of places -/
def nj : Nat → Nat → Nat
  | 0, V => V
  | j + 1, V => nj j V + nj j V

theorem nu_ps : ∀ j, Nu (ps j) (nj j 1)
  | 0 => nu_u
  | j + 1 => nu_d (nu_ps j) (nu_ps j)

theorem nu_p {Y : Type} {s : (Y → Q) → Q} {V : Nat} (n : Nu s V) : ∀ j, Nu (sp (ps j) s) (nj j V)
  | 0 => nu_e (fun y => ((), y)) (fun p => p.2) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) n
  | j + 1 => nu_e (s := sd (sp (ps j) s) (sp (ps j) s)) (X := Sum (Pt j × Y) (Pt j × Y)) (Z := Pt (j + 1) × Y)
      (fun z => Sum.casesOn z (fun p => (Sum.inl p.1, p.2)) (fun p => (Sum.inr p.1, p.2)))
      (fun p => Sum.casesOn (motive := fun _ => Sum (Pt j × Y) (Pt j × Y)) p.1 (fun x => Sum.inl (x, p.2)) (fun x => Sum.inr (x, p.2)))
      (fun p => by
        obtain ⟨x, y⟩ := p
        cases x <;> rfl) (fun z => by cases z <;> rfl) (fun _ => rfl) (nu_d (nu_p n j) (nu_p n j))

/-! ## the vectors -/

/-- the y-th unit vector -/
def bas (y i : Nat) : Q := pick ratR.one ratR.zero (Nat.decEq i y)

theorem bas_e (y : Nat) : bas y y = ratR.one := pick_t _ _ rfl _

theorem bas_n (y i : Nat) (h : i ≠ y) : bas y i = ratR.zero := pick_f _ _ h _

theorem kr0 (i : Nat) (g : Nat → Q) : ∀ n, (∀ y, y < n → i ≠ y) → su n (fun y => ratR.mul (g y) (bas y i)) = ratR.zero := fun n h => by
  rw [su_ext n _ (fun _ => ratR.zero) (fun y hy => by
    rw [bas_n y i (h y hy)]
    lib_ring)]
  exact su_zero n

theorem kr (i : Nat) (g : Nat → Q) : ∀ n, i < n → su n (fun y => ratR.mul (g y) (bas y i)) = g i
  | 0, h => absurd h (Nat.not_lt_zero i)
  | n + 1, h => by
    show ratR.add (ratR.mul (g n) (bas n i)) (su n (fun y => ratR.mul (g y) (bas y i))) = g i
    cases Nat.lt_or_ge i n with
    | inl l =>
      rw [kr i g n l, bas_n n i (fun e => Nat.lt_irrefl n (by rw [e] at l; exact l))]
      lib_ring
    | inr l =>
      have e : i = n := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      subst e
      rw [kr0 i g i (fun y hy e => Nat.lt_irrefl y (by rw [e] at hy; exact hy)), bas_e]
      lib_ring

theorem bas_s (y i : Nat) : bas y i = bas i y := by
  cases Nat.decEq i y with
  | isTrue h => rw [h]
  | isFalse h => rw [bas_n y i h, bas_n i y (fun e => h e.symm)]

theorem t_zero {X K : Type} {T : (X → Q) → K → Q} (h : Ln T) (k : K) : T (fun _ => ratR.zero) k = ratR.zero := by
  have a := h.ln (ratR.neg ratR.one) (fun _ => ratR.zero) (fun _ => ratR.zero) k
  have b := h.ex (fun _ => ratR.add (ratR.mul (ratR.neg ratR.one) ratR.zero) ratR.zero) (fun _ => ratR.zero) (fun _ => by lib_ring) k
  rw [← b]
  refine a.trans ?_
  generalize T (fun _ => ratR.zero) k = z
  lib_ring

theorem t_su {X K : Type} {T : (X → Q) → K → Q} (h : Ln T) (k : K) (g : Nat → Q) (B : Nat → X → Q) : ∀ n, T (fun x => su n (fun y => ratR.mul (g y) (B y x))) k = su n (fun y => ratR.mul (g y) (T (B y) k))
  | 0 => t_zero h k
  | n + 1 => by
    refine (h.ln (g n) (B n) (fun x => su n (fun y => ratR.mul (g y) (B y x))) k).trans ?_
    rw [t_su h k g B n]
    rfl

section
variable {Z : Type} {s : (Z → Q) → Q} {T R : (Z → Q) → Z → Q} {lam : Q} (hs : Sm s) (h : Ob s s T R lam) (V : Nat) (κ : Nat → Z) (κ' : Z → Nat) (hN : Nm' s V κ κ')
  (ρ : Q) (hρ : ratR.mul ρ lam = ratR.one)

/-- the vectors -/
def uu (T : (Z → Q) → Z → Q) (κ : Nat → Z) (κ' : Z → Nat) (k y : Nat) : Q := T (fun x => bas y (κ' x)) (κ k)

include h hN in
theorem am_e (g : Nat → Q) (k : Nat) : am V (uu T κ κ') k g = T (fun x => g (κ' x)) (κ k) := by
  have a := t_su h.lT (κ k) g (fun y x => bas y (κ' x)) V
  have b := h.lT.ex (fun x => su V (fun y => ratR.mul (g y) (bas y (κ' x)))) (fun x => g (κ' x)) (fun x => kr (κ' x) g V (hN.1 x)) (κ k)
  refine Eq.trans ?_ (a.symm.trans b)
  exact su_ext V _ _ (fun y _ => ratR.mul_comm _ _)

include hs hN in
theorem nrm (g : Nat → Q) : su V (fun y => ratR.mul (g y) (g y)) = s (fun x => ratR.mul (g (κ' x)) (g (κ' x))) := by
  rw [hN.2.2.2]
  exact su_ext V _ _ (fun y hy => by
    rw [hN.2.2.1 y hy])

include hs h hN hρ in
/-- **the square of the length** -/
theorem P (g : Nat → Q) : su V (fun y => ratR.mul (g y) (g y)) = su V (fun k => ratR.mul ρ (ratR.mul (am V (uu T κ κ') k g) (am V (uu T κ κ') k g))) := by
  have p := pars hs h (fun x => g (κ' x))
  rw [nrm hs V κ κ' hN g, su_mul, su_ext V _ (fun k => ratR.mul (T (fun x => g (κ' x)) (κ k)) (T (fun x => g (κ' x)) (κ k))) (fun k _ => by rw [am_e h V κ κ' hN g k]),
    ← hN.2.2.2 (fun k => ratR.mul (T (fun x => g (κ' x)) k) (T (fun x => g (κ' x)) k)), p]
  refine Eq.trans ?_ (ratR.mul_assoc _ _ _)
  rw [hρ, ratR.one_mul]

include h hN hρ in
/-- the inverse in the vectors -/
theorem Rl (c : Nat → Q) (y : Nat) (hy : y < V) : su V (fun k => ratR.mul (ratR.mul ρ (c k)) (uu T κ κ' k y)) = R (fun x => c (κ' x)) (κ y) := by
  have a := h.dl (fun x => bas y (κ' x)) (fun x => c (κ' x))
  rw [hN.2.2.2, hN.2.2.2] at a
  have b : su V (fun i => ratR.mul (bas y (κ' (κ i))) (R (fun x => c (κ' x)) (κ i))) = R (fun x => c (κ' x)) (κ y) := by
    rw [su_ext V _ (fun i => ratR.mul (R (fun x => c (κ' x)) (κ i)) (bas i y)) (fun i hi => by
      rw [hN.2.2.1 i hi, bas_s]
      exact ratR.mul_comm _ _)]
    exact kr y (fun i => R (fun x => c (κ' x)) (κ i)) V hy
  rw [b] at a
  rw [su_ext V _ (fun k => ratR.mul ρ (ratR.mul (T (fun x => bas y (κ' x)) (κ k)) (c (κ' (κ k))))) (fun k hk => by
    rw [hN.2.2.1 k hk]
    unfold uu
    generalize T (fun x => bas y (κ' x)) (κ k) = z
    lib_ring), su_mul, a]
  refine (ratR.mul_assoc _ _ _).symm.trans ?_
  rw [hρ, ratR.one_mul]

include h hN hρ in
theorem Or (c : Nat → Q) (j : Nat) (hj : j < V) : am V (uu T κ κ') j (fun y => su V (fun k => ratR.mul (ratR.mul ρ (c k)) (uu T κ κ' k y))) = c j := by
  rw [am_e h V κ κ' hN]
  refine (h.lT.ex _ (R (fun x => c (κ' x))) (fun x => ?_) (κ j)).trans ((h.tr _ _).trans (congrArg c (hN.2.2.1 j hj)))
  rw [Rl h V κ κ' hN ρ hρ c (κ' x) (hN.1 x), hN.2.1]

include h hN hρ in
theorem Co (g : Nat → Q) (y : Nat) (hy : y < V) : su V (fun k => ratR.mul (ratR.mul ρ (am V (uu T κ κ') k g)) (uu T κ κ' k y)) = g y := by
  rw [Rl h V κ κ' hN ρ hρ (fun k => am V (uu T κ κ') k g) y hy]
  refine (h.lR.ex _ (T (fun x => g (κ' x))) (fun x => ?_) (κ y)).trans ((h.rt _ _).trans (congrArg g (hN.2.2.1 y hy)))
  rw [am_e h V κ κ' hN, hN.2.1]
end

/-- **the numbered modes of a form** -/
theorem nums {Y : Type} {s : (Y → Q) → Q} {F : (Sum Y Y → Q) → Q} {T R : (Sum Y Y → Q) → Sum Y Y → Q} {lam ε : Q} {μ : Y → Q} (hc : Cs s F T R lam ε μ) (l1 : YMChain.Pos ratR ratO lam)
    (V : Nat) (κ : Nat → Sum Y Y) (κ' : Sum Y Y → Nat) (hN : Nm' (sd s s) V κ κ') (g : Nat → Q) :
    ratO.le (F (fun x => g (κ' x))) (ratR.add (pot V (uu T κ κ') (fun _ => invQ lam) (fun k => μ (pl (κ k))) g) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) ∧
    ratO.le (pot V (uu T κ κ') (fun _ => invQ lam) (fun k => μ (pl (κ k))) g) (ratR.add (F (fun x => g (κ' x))) (ratR.mul ε (su V (fun y => ratR.mul (g y) (g y))))) := by
  have hr : ratR.mul lam (invQ lam) = ratR.one := mul_invQ _ l1.2
  have r0 := (SphPos.inv_pos _ l1).1
  have e : pot V (uu T κ κ') (fun _ => invQ lam) (fun k => μ (pl (κ k))) g = ratR.mul (invQ lam) (Di s μ (T (fun x => g (κ' x)))) := by
    unfold pot Di
    rw [su_mul, hN.2.2.2]
    exact congrArg (ratR.mul (invQ lam)) (su_ext V _ _ (fun k _ => by rw [am_e hc.ob V κ κ' hN g k]))
  have n : su V (fun y => ratR.mul (g y) (g y)) = Nn s (fun x => g (κ' x)) := nrm (sm_d hc.sm hc.sm) V κ κ' hN g
  have a := hc.up (fun x => g (κ' x))
  have b := hc.dn (fun x => g (κ' x))
  rw [e, n]
  generalize F (fun x => g (κ' x)) = f at a b ⊢
  generalize Di s μ (T (fun x => g (κ' x))) = d at a b ⊢
  generalize Nn s (fun x => g (κ' x)) = z at a b ⊢
  generalize invQ lam = q at hr r0 ⊢
  have a' := ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ a)
  have b' := ratO.mul_nonneg _ _ r0 (to_sub ratR ratO _ _ b)
  constructor
  · refine of_cert ratR ratO _ _ _ a' ?_
    refine Eq.trans ?_ (show ratR.add (ratR.mul q d) (ratR.mul (ratR.mul lam q) (ratR.add (ratR.mul ε z) (ratR.neg f))) = _ from by lib_ring)
    rw [hr]
    lib_ring
  · refine of_cert ratR ratO _ _ _ b' ?_
    refine Eq.trans ?_ (show ratR.add (ratR.mul (ratR.mul lam q) (ratR.add f (ratR.mul ε z))) (ratR.neg (ratR.mul q d)) = _ from by lib_ring)
    rw [hr]
    lib_ring

end NumSys
#print axioms NumSys.nu_u
#print axioms NumSys.nu_e
#print axioms NumSys.nu_d
#print axioms NumSys.nu_ps
#print axioms NumSys.nu_p
#print axioms NumSys.bas_e
#print axioms NumSys.bas_n
#print axioms NumSys.kr0
#print axioms NumSys.kr
#print axioms NumSys.bas_s
#print axioms NumSys.t_zero
#print axioms NumSys.t_su
#print axioms NumSys.am_e
#print axioms NumSys.nrm
#print axioms NumSys.P
#print axioms NumSys.Rl
#print axioms NumSys.Or
#print axioms NumSys.Co
#print axioms NumSys.nums
