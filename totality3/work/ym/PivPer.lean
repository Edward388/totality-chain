/-
  ym/PivPer — T45, CL1-b3 (Band0, region of BandP, step 47m-15m): the product of the pivots does not depend on the numbering of the variables.
    adj      the exchange of the numbers k and k + 1
    two      the exchange of the last two variables leaves the product unchanged (PivRev.swap)
    lift     an operation on the first n variables is one on n + 1
    per      **for every injective σ on {0, …, n − 1} the form F(f ∘ σ) has the same product of the pivots as F(f)**
  With ym/PivMove (triangular shifts) this gives the changes of variables needed for the gauge of the box, which is not treated here.  Rational numbers.
  Lean 4 core only, no axioms.
-/
import ym.PivCat
import ym.PivRev

namespace PivPer

open LibRat LibRing Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.RatORing
open UVRec (to_sub of_cert nn_add)
open YMChain (Pos)
open PivAdd PivMove
open PivFun (tv tv_ext Is)
open PivRev (pos_mul)

/-! ## the exchange of two neighbours -/

def ad0 : Nat → Nat
  | 0 => 1
  | i + 1 => Nat.casesOn i 0 (fun j => j + 2)

def adj : Nat → Nat → Nat
  | 0, i => ad0 i
  | k + 1, i => Nat.casesOn i 0 (fun j => adj k j + 1)

theorem adj_k : ∀ k, adj k k = k + 1
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (adj_k k)

theorem adj_s : ∀ k, adj k (k + 1) = k
  | 0 => rfl
  | k + 1 => congrArg (· + 1) (adj_s k)

theorem adj_lt : ∀ k i, i < k → adj k i = i
  | 0, i, h => absurd h (Nat.not_lt_zero i)
  | _ + 1, 0, _ => rfl
  | k + 1, i + 1, h => congrArg (· + 1) (adj_lt k i (Nat.lt_of_succ_lt_succ h))

theorem adj_gt : ∀ k j, adj k (k + 2 + j) = k + 2 + j
  | 0, j => by
    have e : 0 + 2 + j = j + 1 + 1 := by lib_nat
    rw [e]
    rfl
  | k + 1, j => by
    have e : k + 1 + 2 + j = (k + 2 + j) + 1 := by lib_nat
    rw [e]
    exact congrArg (· + 1) (adj_gt k j)

theorem ad0_ad0 : ∀ i, ad0 (ad0 i) = i
  | 0 => rfl
  | i + 1 => by
    cases i with
    | zero => rfl
    | succ j => rfl

theorem adj_adj : ∀ k i, adj k (adj k i) = i
  | 0, i => ad0_ad0 i
  | k + 1, i => by
    cases i with
    | zero => rfl
    | succ j => exact congrArg (· + 1) (adj_adj k j)

theorem adj_map (k i : Nat) (h : i < k + 2) : adj k i < k + 2 := by
  cases Nat.lt_or_ge i k with
  | inl l => rw [adj_lt k i l]; exact h
  | inr l =>
    cases Nat.lt_or_ge i (k + 1) with
    | inl l' =>
      have e : i = k := Nat.le_antisymm (Nat.le_of_lt_succ l') l
      rw [e, adj_k]
      exact Nat.lt_succ_self _
    | inr l' =>
      have e : i = k + 1 := Nat.le_antisymm (Nat.le_of_lt_succ h) l'
      rw [e, adj_s]
      exact Nat.lt_succ_of_lt (Nat.lt_succ_self k)

/-! ## operations on the variables -/

/-- the form at f ∘ σ has the same product of the pivots -/
def Pm (n : Nat) (σ : Nat → Nat) : Prop := ∀ D : PD n, ok n D → ∃ E : PD n, ok n E ∧ (∀ f, S n E (tv n f) = S n D (tv n (fun i => f (σ i)))) ∧ pd n E = pd n D

theorem pm_id (n : Nat) (σ : Nat → Nat) (h : ∀ i, i < n → σ i = i) : Pm n σ := fun D hD =>
  ⟨D, hD, fun f => congrArg (S n D) (tv_ext n _ _ (fun i hi => (congrArg f (h i hi)).symm)), rfl⟩

theorem pm_comp (n : Nat) (α σ τ : Nat → Nat) (hα : Pm n α) (hσ : Pm n σ) (h : ∀ i, i < n → α (σ i) = τ i) : Pm n τ := fun D hD => by
  obtain ⟨D', a1, a2, a3⟩ := hσ D hD
  obtain ⟨E, b1, b2, b3⟩ := hα D' a1
  refine ⟨E, b1, fun f => ?_, b3.trans a3⟩
  rw [b2 f, a2 (fun i => f (α i))]
  exact congrArg (S n D) (tv_ext n _ _ (fun i hi => congrArg f (h i hi)))

/-- **the last two variables** -/
theorem two (k : Nat) : Pm (k + 2) (adj k) := fun D hD => by
  obtain ⟨⟨p, c, C⟩, ⟨q, G⟩, D2⟩ := D
  obtain ⟨hp, hq, h2⟩ := hD
  have hp : Pos ratR ratO p := hp
  have hq : Pos ratR ratO q := hq
  have hP : Pos ratR ratO (ratR.add (ratR.mul p (ratR.mul c c)) q) := pos_up q _ hq (of_cert ratR ratO _ _ _ (ratO.mul_nonneg _ _ hp.1 (TwistGap.sq0 ratR ratO c)) (by lib_ring))
  have hv : ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (invQ (ratR.add (ratR.mul p (ratR.mul c c)) q)) = ratR.one := mul_invQ _ hP.2
  have v0 := SphPos.inv_pos _ hP
  generalize invQ (ratR.add (ratR.mul p (ratR.mul c c)) q) = v at hv v0
  refine ⟨((ratR.add (ratR.mul p (ratR.mul c c)) q, (ratR.mul v (ratR.mul p c), ln k (ratR.mul v (ratR.mul p c)) C (ln k (ratR.mul v q) G (zc k)))), ((ratR.mul (ratR.mul p q) v, ln k (ratR.neg c) G C), D2)),
    ⟨hP, pos_mul _ _ (pos_mul _ _ hp hq) v0, h2⟩, fun f => ?_, ?_⟩
  · have t : tv k (fun i => f (adj k i)) = tv k f := tv_ext k _ _ (fun i hi => congrArg f (adj_lt k i hi))
    show ratR.add (ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (ratR.mul
        (ratR.add (f (k + 1)) (ratR.add (ratR.mul (ratR.mul v (ratR.mul p c)) (f k)) (ev k (ln k (ratR.mul v (ratR.mul p c)) C (ln k (ratR.mul v q) G (zc k))) (tv k f))))
        (ratR.add (f (k + 1)) (ratR.add (ratR.mul (ratR.mul v (ratR.mul p c)) (f k)) (ev k (ln k (ratR.mul v (ratR.mul p c)) C (ln k (ratR.mul v q) G (zc k))) (tv k f))))))
      (ratR.add (ratR.mul (ratR.mul (ratR.mul p q) v) (ratR.mul (ratR.add (f k) (ev k (ln k (ratR.neg c) G C) (tv k f))) (ratR.add (f k) (ev k (ln k (ratR.neg c) G C) (tv k f))))) (S k D2 (tv k f))) =
      ratR.add (ratR.mul p (ratR.mul (ratR.add (f (adj k (k + 1))) (ratR.add (ratR.mul c (f (adj k k))) (ev k C (tv k (fun i => f (adj k i))))))
        (ratR.add (f (adj k (k + 1))) (ratR.add (ratR.mul c (f (adj k k))) (ev k C (tv k (fun i => f (adj k i))))))))
      (ratR.add (ratR.mul q (ratR.mul (ratR.add (f (adj k k)) (ev k G (tv k (fun i => f (adj k i))))) (ratR.add (f (adj k k)) (ev k G (tv k (fun i => f (adj k i))))))) (S k D2 (tv k (fun i => f (adj k i)))))
    rw [t, adj_k, adj_s, ev_ln, ev_ln, ev_ln, zc_ev]
    generalize f (k + 1) = Y
    generalize f k = X
    generalize ev k C (tv k f) = C'
    generalize ev k G (tv k f) = G'
    generalize S k D2 (tv k f) = T
    have e := congrArg (fun z => ratR.add z T) (PivRev.swap p q c v X Y C' G' hv)
    refine Eq.trans ?_ (e.symm.trans ?_)
    · lib_ring
    · lib_ring
  · show ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (ratR.mul (ratR.mul (ratR.mul p q) v) (pd k D2)) = ratR.mul p (ratR.mul q (pd k D2))
    generalize pd k D2 = T
    have e : ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) (ratR.mul (ratR.mul (ratR.mul p q) v) T) = ratR.mul (ratR.mul (ratR.add (ratR.mul p (ratR.mul c c)) q) v) (ratR.mul p (ratR.mul q T)) := by lib_ring
    rw [e, hv, ratR.one_mul]

/-! ## one variable more -/

theorem unit : ∀ (N j : Nat), j < N → ∃ c : Vc N, ∀ f, ev N c (tv N f) = f j
  | 0, j, h => absurd h (Nat.not_lt_zero j)
  | N + 1, j, h => by
    cases Nat.lt_or_ge j N with
    | inl l =>
      obtain ⟨c, hc⟩ := unit N j l
      refine ⟨(ratR.zero, c), fun f => ?_⟩
      show ratR.add (ratR.mul ratR.zero (f N)) (ev N c (tv N f)) = f j
      rw [hc f]
      generalize f N = a
      generalize f j = b
      lib_ring
    | inr l =>
      have e : j = N := Nat.le_antisymm (Nat.le_of_lt_succ h) l
      refine ⟨(ratR.one, zc N), fun f => ?_⟩
      show ratR.add (ratR.mul ratR.one (f N)) (ev N (zc N) (tv N f)) = f j
      rw [zc_ev, e]
      generalize f N = a
      lib_ring

/-- a linear form at f ∘ σ -/
theorem pull (N : Nat) (σ : Nat → Nat) : ∀ (n : Nat) (c : Vc n), (∀ i, i < n → σ i < N) → ∃ c' : Vc N, ∀ f, ev N c' (tv N f) = ev n c (tv n (fun i => f (σ i)))
  | 0, _, _ => ⟨zc N, fun f => zc_ev N _⟩
  | n + 1, c, h => by
    obtain ⟨a, ha⟩ := pull N σ n c.2 (fun i hi => h i (Nat.lt_succ_of_lt hi))
    obtain ⟨b, hb⟩ := unit N (σ n) (h n (Nat.lt_succ_self n))
    refine ⟨ln N c.1 b a, fun f => ?_⟩
    rw [ev_ln, ha f, hb f]
    rfl

theorem lift (n : Nat) (σ : Nat → Nat) (hn : σ n = n) (hm : ∀ i, i < n → σ i < n) (h : Pm n σ) : Pm (n + 1) σ := fun D hD => by
  obtain ⟨⟨p, c⟩, D2⟩ := D
  obtain ⟨hp, h2⟩ := hD
  obtain ⟨E2, a1, a2, a3⟩ := h D2 h2
  obtain ⟨c', hc⟩ := pull n σ n c hm
  refine ⟨((p, c'), E2), ⟨hp, a1⟩, fun f => ?_, congrArg (ratR.mul p) a3⟩
  show ratR.add (ratR.mul p (ratR.mul (ratR.add (f n) (ev n c' (tv n f))) (ratR.add (f n) (ev n c' (tv n f))))) (S n E2 (tv n f)) =
    ratR.add (ratR.mul p (ratR.mul (ratR.add (f (σ n)) (ev n c (tv n (fun i => f (σ i))))) (ratR.add (f (σ n)) (ev n c (tv n (fun i => f (σ i))))))) (S n D2 (tv n (fun i => f (σ i))))
  rw [hc f, a2 f, hn]

/-- **a variable brought to the end** -/
theorem bring : ∀ (n a : Nat), a ≤ n → ∃ α β : Nat → Nat, Pm (n + 1) α ∧ α n = a ∧ (∀ i, α (β i) = i) ∧ (∀ i, β (α i) = i) ∧ (∀ i, i < n + 1 → α i < n + 1) ∧
    (∀ i, i < n + 1 → β i < n + 1) ∧ ∀ i, n < i → α i = i
  | 0, a, h => ⟨fun i => i, fun i => i, pm_id 1 _ (fun _ _ => rfl), (Nat.le_antisymm h (Nat.zero_le a)).symm, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩
  | n + 1, a, h => by
    cases Nat.lt_or_ge n a with
    | inl l =>
      exact ⟨fun i => i, fun i => i, pm_id (n + 2) _ (fun _ _ => rfl), Nat.le_antisymm l h, fun _ => rfl, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩
    | inr l =>
      obtain ⟨α, β, p1, p2, p3, p4, p5, p6, p7⟩ := bring n a l
      have p8 : ∀ i, i < n + 2 → α i < n + 2 := fun i hi => by
        cases Nat.lt_or_ge i (n + 1) with
        | inl q => exact Nat.lt_succ_of_lt (p5 i q)
        | inr q => rw [p7 i q]; exact hi
      have p9 : ∀ i, n < i → β i = i := fun i hi => (congrArg β (p7 i hi)).symm.trans (p4 i)
      refine ⟨fun i => α (adj n i), fun i => adj n (β i), pm_comp (n + 2) α (adj n) _ (lift (n + 1) α (p7 (n + 1) (Nat.lt_succ_self n)) p5 p1) (two n) (fun _ _ => rfl), ?_, fun i => ?_, fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
      · show α (adj n (n + 1)) = a
        rw [adj_s, p2]
      · show α (adj n (adj n (β i))) = i
        rw [adj_adj, p3]
      · show adj n (β (α (adj n i))) = i
        rw [p4, adj_adj]
      · exact p8 _ (adj_map n i hi)
      · refine adj_map n _ ?_
        cases Nat.lt_or_ge i (n + 1) with
        | inl q => exact Nat.lt_succ_of_lt (p6 i q)
        | inr q => rw [p9 i q]; exact hi
      · obtain ⟨j, hj⟩ : ∃ j, i = n + 2 + j := ⟨i - (n + 2), (LibNatSub.add_sub_of_le hi).symm⟩
        show α (adj n i) = i
        rw [hj, adj_gt, ← hj]
        exact p7 i (Nat.lt_of_succ_lt hi)

/-- **every numbering** -/
theorem all : ∀ (n : Nat) (σ : Nat → Nat), (∀ i, i < n → σ i < n) → (∀ i j, i < n → j < n → σ i = σ j → i = j) → Pm n σ
  | 0, _, _, _ => fun D _ => ⟨D, trivial, fun _ => rfl, rfl⟩
  | n + 1, σ, hm, hi => by
    have ln := Nat.lt_succ_self n
    obtain ⟨α, β, p1, p2, p3, p4, _, p6, _⟩ := bring n (σ n) (Nat.le_of_lt_succ (hm n ln))
    have e : β (σ n) = n := by rw [← p2]; exact p4 n
    have back : ∀ i j, β (σ i) = β (σ j) → σ i = σ j := fun i j h => (p3 (σ i)).symm.trans ((congrArg α h).trans (p3 (σ j)))
    have m' : ∀ i, i < n → β (σ i) < n := fun i h => by
      cases Nat.lt_or_ge (β (σ i)) n with
      | inl l => exact l
      | inr l =>
        have q : β (σ i) = n := Nat.le_antisymm (Nat.le_of_lt_succ (p6 _ (hm i (Nat.lt_succ_of_lt h)))) l
        have r := hi i n (Nat.lt_succ_of_lt h) ln (back i n (q.trans e.symm))
        rw [r] at h
        exact absurd h (Nat.lt_irrefl n)
    have r := all n (fun i => β (σ i)) m' (fun i j h1 h2 h => hi i j (Nat.lt_succ_of_lt h1) (Nat.lt_succ_of_lt h2) (back i j h))
    exact pm_comp (n + 1) α (fun i => β (σ i)) σ p1 (lift n _ e m' r) (fun i _ => p3 (σ i))

/-- **the product of the pivots does not depend on the numbering** -/
theorem per (n : Nat) (D E : PD n) (F : (Nat → Q) → Q) (σ : Nat → Nat) (hm : ∀ i, i < n → σ i < n) (hi : ∀ i j, i < n → j < n → σ i = σ j → i = j)
    (hD : Is n D F) (hE : Is n E (fun f => F (fun i => f (σ i)))) : pd n E = pd n D := by
  obtain ⟨E', a, b, c⟩ := all n σ hm hi D hD.1
  exact (PivCat.uniq n E E' _ _ hE ⟨a, fun f => (b f).trans (hD.2 _)⟩ (fun _ => rfl)).trans c

end PivPer
#print axioms PivPer.adj_k
#print axioms PivPer.adj_s
#print axioms PivPer.adj_lt
#print axioms PivPer.adj_gt
#print axioms PivPer.ad0_ad0
#print axioms PivPer.adj_adj
#print axioms PivPer.adj_map
#print axioms PivPer.pm_id
#print axioms PivPer.pm_comp
#print axioms PivPer.two
#print axioms PivPer.unit
#print axioms PivPer.pull
#print axioms PivPer.lift
#print axioms PivPer.bring
#print axioms PivPer.all
#print axioms PivPer.per
