/-
  T209 (Lawvere–Mitchell), direction A, part 6. found/EtZ6 — the natural
  numbers object of the category of sets of a model of ZF: ω with zero ∅
  and the successor function n ↦ n ∪ {n}; for every set X, x0 ∈ X and
  f : X → X there is exactly one u : ω → X with u(0) = x0 and
  u(n + 1) = f(u(n)). The function u is the least set of pairs closed under
  the two equations (separation in ω × X); it is a function by induction
  on ω.

  Lean 4 core only, hand-written proofs, no axioms.
-/
import found.EtZ5
import found.IZ6

namespace Found

namespace IZ

open FO FOCT NBGc

variable (M : ZM)

/-- m = n ∪ {n} -/
def Succ (m n : M.D) : Prop := ∀ s, In M s m ↔ (In M s n ∨ Ceq M.R s n)

theorem def_Succ (i j : Nat) : Def M (fun v => Succ M (v i) (v j)) :=
  def_congr M (fun _ => Iff.rfl) (def_all M (def_iff M (def_mem M 0 (i + 1))
    (def_or M (def_mem M 0 (j + 1)) (def_ceq M 0 (j + 1)))))

theorem succ_resp {m n m' n' : M.D} (em : Ceq M.R m m') (en : Ceq M.R n n') (h : Succ M m n) : Succ M m' n' :=
  fun s => ((em s).symm.trans (h s)).trans
    ⟨fun o => o.elim (fun a => .inl ((en s).1 a)) (fun c => .inr (ceq_trans M.R c en)),
     fun o => o.elim (fun a => .inl ((en s).2 a)) (fun c => .inr (ceq_trans M.R c (ceq_symm M.R en)))⟩

/-- the successor is injective on transitive sets -/
theorem succ_inj {m n n' : M.D} (hn : Trans M n) (h1 : Succ M m n) (h2 : Succ M m n') : Ceq M.R n n' :=
  match (h2 n).1 ((h1 n).2 (.inr (ceq_refl M.R n))), (h1 n').1 ((h2 n').2 (.inr (ceq_refl M.R n'))) with
  | _, .inr b => ceq_symm M.R b
  | .inr a, .inl _ => a
  | .inl a, .inl b => (not_mem_self M n (hn n' n b a)).elim

/-- a set of pairs closed under the recursion equations -/
def Cl (R e x0 f : M.D) : Prop :=
  (∀ p, OPs M.R p e x0 → In M p R) ∧
  ∀ p n x m y q, In M p R → OPs M.R p n x → Succ M m n → InG M f x y → OPs M.R q m y → In M q R

theorem def_Cl (r a b c : Nat) : Def M (fun v => Cl M (v r) (v a) (v b) (v c)) :=
  def_and M (def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_op M 0 (a + 1) (b + 1)) (def_mem M 0 (r + 1)))))
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_all M (def_all M (def_all M (def_all M
      (def_imp M (def_mem M 5 (r + 6)) (def_imp M (def_op M 5 4 3) (def_imp M (def_Succ M 2 4)
        (def_imp M (def_InG M (c + 6) 3 1) (def_imp M (def_op M 0 2 1) (def_mem M 0 (r + 6))))))))))))))

/-- ω is a natural numbers object -/
theorem nno : ∃ w e sc, In M e w ∧ (∀ s, ¬ In M s e) ∧ IsFn M w w sc ∧ (∀ n m, InG M sc n m ↔ In M n w ∧ Succ M m n) ∧
    ∀ X x0 f, In M x0 X → IsFn M X X f → ∃ u, IsFn M w X u ∧ InG M u e x0 ∧
      (∀ n m x y, InG M sc n m → InG M u n x → InG M f x y → InG M u m y) ∧
      ∀ u', IsFn M w X u' → InG M u' e x0 → (∀ n m x y, InG M sc n m → InG M u' n x → InG M f x y → InG M u' m y) →
        Ceq M.R u' u := by
  match omega_exists M with
  | ⟨w, hw, hmin⟩ =>
  have word := omega_ord M hw hmin
  match hw.1 with
  | ⟨e, he, hne⟩ =>
  have msucc : ∀ n m, In M n w → Succ M m n → In M m w := fun n m hn hs => match hw.2 n hn with
    | ⟨y, hy, hys⟩ => mem_ceq_l M (fun s => (hys s).trans (hs s).symm) hy
  -- the successor function
  let Qs : (Nat → M.D) → Prop := fun v => ∃ n m, OPs M.R (v 0) n m ∧ Succ M m n
  have hQs : Def M Qs := def_congr M (fun _ => Iff.rfl) (def_ex M (def_ex M (def_and M (def_op M 2 1 0) (def_Succ M 0 1))))
  match prod_ex M w w with
  | ⟨ww, hww⟩ => match sep M hQs (fun _ => M.d0) ww with
  | ⟨sc, hsc⟩ =>
  have ingSc : ∀ n m, InG M sc n m ↔ In M n w ∧ Succ M m n := fun n m =>
    ⟨fun ⟨r, hr, hop⟩ => match ((hsc r).1 hr).2, (hww r).1 ((hsc r).1 hr).1 with
      | ⟨n0, m0, hr0, hs0⟩, ⟨n1, _, hn1, _, hr1⟩ =>
        have e0 := op_inj' M hr0 hop
        have e1 := op_inj' M hr1 hop
        ⟨mem_ceq_l M e1.1 hn1, succ_resp M e0.2 e0.1 hs0⟩,
     fun ⟨hn, hs⟩ => match op_exists M n m with
      | ⟨r, hr⟩ => ⟨r, (hsc r).2 ⟨(hww r).2 ⟨n, m, hn, msucc n m hn hs, hr⟩, n, m, hr, hs⟩, hr⟩⟩
  have scF : IsFn M w w sc := ⟨fun r hr => (hww r).1 ((hsc r).1 hr).1,
    fun n hn => match hw.2 n hn with
      | ⟨y, _, hys⟩ => ⟨y, (ingSc n y).2 ⟨hn, hys⟩⟩,
    fun n m m' h1 h2 => fun s => (((ingSc n m).1 h1).2 s).trans (((ingSc n m').1 h2).2 s).symm⟩
  refine ⟨w, e, sc, he, hne, scF, ingSc, fun X x0 f hx0 hf => ?_⟩
  -- the least closed set of pairs
  let Pu : (Nat → M.D) → Prop := fun v => ∀ R, Cl M R (v 1) (v 2) (v 3) → In M (v 0) R
  have hPu : Def M Pu := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_Cl M 0 2 3 4) (def_mem M 1 0)))
  match prod_ex M w X with
  | ⟨wX, hwX⟩ => match sep M hPu (fun n => match n with | 0 => e | 1 => x0 | _ => f) wX with
  | ⟨u, hu⟩ =>
  have clU : Cl M u e x0 f :=
    ⟨fun p hp => (hu p).2 ⟨(hwX p).2 ⟨e, x0, he, hx0, hp⟩, fun R hR => hR.1 p hp⟩,
     fun p n x m y q hp hpo hs hxy hq =>
      have hp' := (hu p).1 hp
      match (hwX p).1 hp'.1 with
      | ⟨n1, _, hn1, _, hp1⟩ =>
        have hn : In M n w := mem_ceq_l M (op_inj' M hp1 hpo).1 hn1
        (hu q).2 ⟨(hwX q).2 ⟨m, y, msucc n m hn hs, (ing_dom M hf hxy).2, hq⟩,
          fun R hR => hR.2 p n x m y q (hp'.2 R hR) hpo hs hxy hq⟩⟩
  have uSub : ∀ R, Cl M R e x0 f → ∀ p, In M p u → In M p R := fun R hR p hp => ((hu p).1 hp).2 R hR
  have uDom : ∀ n x, InG M u n x → In M n w ∧ In M x X := fun n x ⟨p, hp, hop⟩ =>
    match (hwX p).1 ((hu p).1 hp).1 with
    | ⟨n1, x1, hn1, hx1, hp1⟩ =>
      have e1 := op_inj' M hp1 hop
      ⟨mem_ceq_l M e1.1 hn1, mem_ceq_l M e1.2 hx1⟩
  -- the value at zero is unique
  let Q0 : (Nat → M.D) → Prop := fun v => ∀ x, OPs M.R (v 0) (v 1) x → Ceq M.R x (v 2)
  have hQ0 : Def M Q0 := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_op M 1 2 0) (def_ceq M 0 3)))
  have zero_uniq : ∀ x, InG M u e x → Ceq M.R x x0 := match sep M hQ0 (fun n => match n with | 0 => e | _ => x0) u with
    | ⟨R0, hR0⟩ =>
      have cl0 : Cl M R0 e x0 f :=
        ⟨fun p hp => (hR0 p).2 ⟨clU.1 p hp, fun x hx => ceq_symm M.R (op_inj' M hp hx).2⟩,
         fun p n x m y q hp hpo hs hxy hq => (hR0 q).2 ⟨clU.2 p n x m y q ((hR0 p).1 hp).1 hpo hs hxy hq,
          fun x' hq' => (hne n (mem_ceq_r M (op_inj' M hq hq').1 ((hs n).2 (.inr (ceq_refl M.R n))))).elim⟩⟩
      fun x ⟨p, hp, hop⟩ => ((hR0 p).1 (uSub R0 cl0 p hp)).2 x hop
  -- induction on ω: one value at each n
  let QT : (Nat → M.D) → Prop := fun v => (∃ x, InG M (v 1) (v 0) x) ∧ ∀ x x', InG M (v 1) (v 0) x → InG M (v 1) (v 0) x' → Ceq M.R x x'
  have hQT : Def M QT := def_and M (def_congr M (fun _ => Iff.rfl) (def_ex M (def_InG M 2 1 0)))
    (def_congr M (fun _ => Iff.rfl) (def_all M (def_all M (def_imp M (def_InG M 3 2 1) (def_imp M (def_InG M 3 2 0) (def_ceq M 1 0))))))
  match sep M hQT (fun _ => u) w with
  | ⟨T, hT⟩ =>
  have ex0 : InG M u e x0 := match op_exists M e x0 with
    | ⟨p, hp⟩ => ⟨p, clU.1 p hp, hp⟩
  have stepT : ∀ n, In M n T → ∀ m, In M m w → Succ M m n → In M m T := fun n hnT m hm hs => by
    match (hT n).1 hnT with
    | ⟨hn, ⟨x, hx⟩, huniq⟩ =>
    match hf.2.1 x (uDom n x hx).2 with
    | ⟨y, hfy⟩ =>
    -- every value at m comes from a value at n
    let Q1 : (Nat → M.D) → Prop := fun v => ∀ y', OPs M.R (v 0) (v 1) y' → ∃ x', InG M (v 2) (v 3) x' ∧ InG M (v 4) x' y'
    have hQ1 : Def M Q1 := def_congr M (fun _ => Iff.rfl) (def_all M (def_imp M (def_op M 1 2 0)
      (def_ex M (def_and M (def_InG M 4 5 0) (def_InG M 6 0 1)))))
    match sep M hQ1 (fun k => match k with | 0 => m | 1 => u | 2 => n | _ => f) u with
    | ⟨R1, hR1⟩ =>
    have cl1 : Cl M R1 e x0 f :=
      ⟨fun p hp => (hR1 p).2 ⟨clU.1 p hp, fun y' hy' =>
          (hne n (mem_ceq_r M (ceq_symm M.R (op_inj' M hp hy').1) ((hs n).2 (.inr (ceq_refl M.R n))))).elim⟩,
       fun p n1 x1 m1 y1 q hp hpo hs1 hxy1 hq => (hR1 q).2 ⟨clU.2 p n1 x1 m1 y1 q ((hR1 p).1 hp).1 hpo hs1 hxy1 hq,
        fun y' hq' =>
          have eo := op_inj' M hq hq'
          have hun : InG M u n1 x1 := ⟨p, ((hR1 p).1 hp).1, hpo⟩
          have hn1 : Ord M n1 := ord_mem M word (uDom n1 x1 hun).1
          have en : Ceq M.R n1 n := succ_inj M hn1.1 (succ_resp M eo.1 (ceq_refl M.R n1) hs1) hs
          ⟨x1, ing_resp M (ceq_refl M.R u) en (ceq_refl M.R x1) hun, ing_resp M (ceq_refl M.R f) (ceq_refl M.R x1) eo.2 hxy1⟩⟩⟩
    have back : ∀ y', InG M u m y' → InG M f x y' := fun y' ⟨p, hp, hop⟩ =>
      match ((hR1 p).1 (uSub R1 cl1 p hp)).2 y' hop with
      | ⟨x', hx', hfx'⟩ => ing_resp M (ceq_refl M.R f) (huniq x' x hx' hx) (ceq_refl M.R y') hfx'
    match op_exists M m y with
    | ⟨q, hq⟩ =>
    match hx with
    | ⟨p, hp, hop⟩ =>
    exact (hT m).2 ⟨hm, ⟨y, q, clU.2 p n x m y q hp hop hs hfy hq, hq⟩,
      fun y1 y2 h1 h2 => hf.2.2 x y1 y2 (back y1 h1) (back y2 h2)⟩
  have indT : Ind M T :=
    ⟨⟨e, (hT e).2 ⟨he, ⟨x0, ex0⟩, fun x x' h1 h2 => ceq_trans M.R (zero_uniq x h1) (ceq_symm M.R (zero_uniq x' h2))⟩, hne⟩,
     fun n hnT => match hw.2 n ((hT n).1 hnT).1 with
      | ⟨m, hm, hs⟩ => ⟨m, stepT n hnT m hm hs, hs⟩⟩
  have allT : ∀ n, In M n w → In M n T := fun n hn => hmin n hn T indT
  have uF : IsFn M w X u := ⟨fun p hp => (hwX p).1 ((hu p).1 hp).1, fun n hn => ((hT n).1 (allT n hn)).2.1,
    fun n x x' h1 h2 => ((hT n).1 (allT n (uDom n x h1).1)).2.2 x x' h1 h2⟩
  refine ⟨u, uF, ex0, fun n m x y hsc ⟨p, hp, hop⟩ hfy => match op_exists M m y with
    | ⟨q, hq⟩ => ⟨q, clU.2 p n x m y q hp hop ((ingSc n m).1 hsc).2 hfy hq, hq⟩, fun u' hu' h0 hst => ?_⟩
  have clU' : Cl M u' e x0 f :=
    ⟨fun p hp => match h0 with
      | ⟨p', hp', hop'⟩ => mem_ceq_l M (op_uniq M hop' hp) hp',
     fun p n x m y q hp hpo hs hxy hq =>
      match hst n m x y ((ingSc n m).2 ⟨(ing_dom M hu' ⟨p, hp, hpo⟩).1, hs⟩) ⟨p, hp, hpo⟩ hxy with
      | ⟨q', hq', hoq'⟩ => mem_ceq_l M (op_uniq M hoq' hq) hq'⟩
  exact fn_ext M hu' uF (fun n x => ⟨fun h => match uF.2.1 n (ing_dom M hu' h).1 with
      | ⟨x', ⟨p, hp, hop⟩⟩ => ing_resp M (ceq_refl M.R u) (ceq_refl M.R n)
          (hu'.2.2 n x' x ⟨p, uSub u' clU' p hp, hop⟩ h) ⟨p, hp, hop⟩,
    fun ⟨p, hp, hop⟩ => ⟨p, uSub u' clU' p hp, hop⟩⟩)

end IZ

end Found

#print axioms Found.IZ.def_Succ
#print axioms Found.IZ.succ_resp
#print axioms Found.IZ.succ_inj
#print axioms Found.IZ.def_Cl
#print axioms Found.IZ.nno
