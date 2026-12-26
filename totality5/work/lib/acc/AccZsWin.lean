import found.Pnp2559
/-
  lib/acc/AccZsWin.lean — T46 shared library, P vs NP cell 5' (round 398, wall W60: zero-sum blocks with polynomial
  loss). In every window of L = 10(t+1) columns g 0, ..., g (L-1) (vectors mod 6 in t+1 coordinates) an explicit
  nonempty zero-sum subset is chosen (zs_win): the subset zs t g is the first Boolean list in a finite enumeration
  (allB, firstL) that passes the test, and if no list passed, the columns would be zero-sum free, against the linear
  Davenport bound Found.Pnp2559.zsf_bound (window 5). No choice: the subset is a defined function of g.
    gl_mk, mem_consM, mem_appL, mem_appR, mk_mem, first_spec, anyN_false, anyN_true, zz_beq, zs_win, zs_size
  Lean 4 core only, proofs by hand, no axioms.
-/
namespace LibAccZsWin
open LibMod (md)
open Found.Pnp2557 (zz)
open Found.Pnp2558 (ss ss_congr ZSF)
open Found.Pnp2559 (zsf_bound)

/-- read a Boolean list as a selector (false past its end). -/
def gl : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: l, i + 1 => gl l i

/-- the list s o, s (o+1), ..., s (o+L-1). -/
def mk (s : Nat → Bool) : Nat → Nat → List Bool
  | 0, _ => []
  | L + 1, o => s o :: mk s L (o + 1)

def consM (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | l :: ls => (b :: l) :: consM b ls

/-- all Boolean lists of length L. -/
def allB : Nat → List (List Bool)
  | 0 => [[]]
  | L + 1 => consM true (allB L) ++ consM false (allB L)

/-- some f i with i < L is true. -/
def anyN (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | L + 1 => anyN f L || f L

def firstL (p : List Bool → Bool) : List (List Bool) → List Bool
  | [] => []
  | l :: ls => cond (p l) l (firstL p ls)

theorem gl_mk (s : Nat → Bool) : ∀ L o i, i < L → gl (mk s L o) i = s (o + i)
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | L + 1, o, 0, _ => rfl
  | L + 1, o, i + 1, h => by
    show gl (mk s L (o + 1)) i = s (o + (i + 1))
    rw [gl_mk s L (o + 1) i (Nat.lt_of_succ_lt_succ h), Nat.add_assoc, Nat.add_comm 1 i]

theorem mem_consM (b : Bool) (l : List Bool) : ∀ ls : List (List Bool), List.Mem l ls → List.Mem (b :: l) (consM b ls)
  | [], h => nomatch h
  | _ :: _, .head _ => List.Mem.head _
  | _ :: ls, .tail _ h => List.Mem.tail _ (mem_consM b l ls h)

theorem mem_appL (x : List Bool) : ∀ (a b : List (List Bool)), List.Mem x a → List.Mem x (a ++ b)
  | [], _, h => nomatch h
  | _ :: _, _, .head _ => List.Mem.head _
  | _ :: a, b, .tail _ h => List.Mem.tail _ (mem_appL x a b h)

theorem mem_appR (x : List Bool) : ∀ (a b : List (List Bool)), List.Mem x b → List.Mem x (a ++ b)
  | [], _, h => h
  | _ :: a, b, h => List.Mem.tail _ (mem_appR x a b h)

theorem mk_mem (s : Nat → Bool) : ∀ L o, List.Mem (mk s L o) (allB L)
  | 0, _ => List.Mem.head _
  | L + 1, o => by
    show List.Mem (s o :: mk s L (o + 1)) (consM true (allB L) ++ consM false (allB L))
    cases s o with
    | true => exact mem_appL _ _ _ (mem_consM true _ _ (mk_mem s L (o + 1)))
    | false => exact mem_appR _ _ _ (mem_consM false _ _ (mk_mem s L (o + 1)))

theorem first_spec (p : List Bool → Bool) (l : List Bool) : ∀ ls : List (List Bool), List.Mem l ls → p l = true →
    p (firstL p ls) = true
  | [], h, _ => nomatch h
  | l' :: ls, m, hp => by
    show p (cond (p l') l' (firstL p ls)) = true
    cases hq : p l' with
    | true => exact hq
    | false =>
      match m with
      | .head _ => rw [hq] at hp; exact absurd hp (fun w => Bool.noConfusion w)
      | .tail _ m' => exact first_spec p l ls m' hp

theorem anyN_false (f : Nat → Bool) : ∀ L, anyN f L = false → ∀ i, i < L → f i = false
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | L + 1, h, i, hi => by
    have h' : (anyN f L || f L) = false := h
    cases h1 : anyN f L with
    | true => rw [h1] at h'; exact absurd h' (fun w => Bool.noConfusion w)
    | false =>
      cases h2 : f L with
      | true => rw [h1, h2] at h'; exact absurd h' (fun w => Bool.noConfusion w)
      | false =>
        match Nat.lt_or_ge i L with
        | .inl l => exact anyN_false f L h1 i l
        | .inr g => rw [Nat.le_antisymm (Nat.le_of_lt_succ hi) g]; exact h2

theorem anyN_true (f : Nat → Bool) : ∀ L, anyN f L = true → ∃ i, i < L ∧ f i = true
  | 0, h => absurd h (fun w => Bool.noConfusion w)
  | L + 1, h => by
    have h' : (anyN f L || f L) = true := h
    cases h1 : anyN f L with
    | true => match anyN_true f L h1 with
      | ⟨i, hi, e⟩ => exact ⟨i, Nat.lt_succ_of_lt hi, e⟩
    | false =>
      cases h2 : f L with
      | true => exact ⟨L, Nat.lt_succ_self L, h2⟩
      | false => rw [h1, h2] at h'; exact absurd h' (fun w => Bool.noConfusion w)

theorem zz_beq (x : Nat) (h : Nat.beq x 1 = true) : x = 1 := Nat.eq_of_beq_eq_true h

/-- the test: zero-sum in t+1 coordinates, and nonempty. -/
def tst (t : Nat) (g : Nat → Nat → Nat) (l : List Bool) : Bool :=
  Nat.beq (zz (t + 1) (ss g (gl l) (10 * (t + 1)))) 1 && anyN (gl l) (10 * (t + 1))

/-- the chosen subset of the window g 0, ..., g (10(t+1)-1). -/
def zs (t : Nat) (g : Nat → Nat → Nat) : Nat → Bool := gl (firstL (tst t g) (allB (10 * (t + 1))))

/-- **Explicit zero-sum subset in every window of 10(t+1) columns.** -/
theorem zs_win (t : Nat) (g : Nat → Nat → Nat) :
    zz (t + 1) (ss g (zs t g) (10 * (t + 1))) = 1 ∧ anyN (zs t g) (10 * (t + 1)) = true := by
  cases hp : tst t g (firstL (tst t g) (allB (10 * (t + 1)))) with
  | true =>
    have hp' : (Nat.beq (zz (t + 1) (ss g (zs t g) (10 * (t + 1)))) 1 && anyN (zs t g) (10 * (t + 1))) = true := hp
    cases h1 : Nat.beq (zz (t + 1) (ss g (zs t g) (10 * (t + 1)))) 1 with
    | false => rw [h1] at hp'; exact absurd hp' (fun w => Bool.noConfusion w)
    | true =>
      cases h2 : anyN (zs t g) (10 * (t + 1)) with
      | false => rw [h1, h2] at hp'; exact absurd hp' (fun w => Bool.noConfusion w)
      | true => exact ⟨zz_beq _ h1, rfl⟩
  | false =>
    exfalso
    have hz : ZSF (t + 1) g (10 * (t + 1)) := by
      intro s hs j hj
      have hm := mk_mem s (10 * (t + 1)) 0
      have hq : tst t g (mk s (10 * (t + 1)) 0) = false := by
        cases hq : tst t g (mk s (10 * (t + 1)) 0) with
        | false => rfl
        | true => rw [first_spec (tst t g) _ _ hm hq] at hp; exact absurd hp (fun w => Bool.noConfusion w)
      have he : ∀ i, ss g (gl (mk s (10 * (t + 1)) 0)) (10 * (t + 1)) i = ss g s (10 * (t + 1)) i :=
        ss_congr g _ s (10 * (t + 1)) (fun j hj => by rw [gl_mk s _ 0 j hj, Nat.zero_add])
      have hzz : zz (t + 1) (ss g (gl (mk s (10 * (t + 1)) 0)) (10 * (t + 1))) = 1 := by
        rw [Found.Pnp2558.zz_congr (t + 1) _ _ he]; exact hs
      have hq' : (Nat.beq (zz (t + 1) (ss g (gl (mk s (10 * (t + 1)) 0)) (10 * (t + 1)))) 1
          && anyN (gl (mk s (10 * (t + 1)) 0)) (10 * (t + 1))) = false := hq
      rw [hzz] at hq'
      have ha : anyN (gl (mk s (10 * (t + 1)) 0)) (10 * (t + 1)) = false := hq'
      have e := anyN_false _ _ ha j hj
      rw [gl_mk s _ 0 j hj, Nat.zero_add] at e
      exact e
    exact Nat.lt_irrefl _ (zsf_bound t g _ hz)

/-- the chosen subset lies in the window and is nonempty. -/
theorem zs_size (t : Nat) (g : Nat → Nat → Nat) : ∃ i, i < 10 * (t + 1) ∧ zs t g i = true :=
  anyN_true _ _ (zs_win t g).2

end LibAccZsWin

#print axioms LibAccZsWin.gl_mk
#print axioms LibAccZsWin.mem_consM
#print axioms LibAccZsWin.mem_appL
#print axioms LibAccZsWin.mem_appR
#print axioms LibAccZsWin.mk_mem
#print axioms LibAccZsWin.first_spec
#print axioms LibAccZsWin.anyN_false
#print axioms LibAccZsWin.anyN_true
#print axioms LibAccZsWin.zz_beq
#print axioms LibAccZsWin.zs_win
#print axioms LibAccZsWin.zs_size
