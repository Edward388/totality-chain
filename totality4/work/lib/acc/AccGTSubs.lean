/-
  lib/acc/AccGTSubs.lean — T46 shared library, P vs NP cell 5' (round 1661, MixLB route (g1), step 1): the binomial
  coefficient of a gate count as a sum of AND gates over subsets. For a list ws of wire indices and wire values f,
  subs ws k lists the k-element sub-lists of ws (the Pascal recursion, appL and consAll by hand); subs_count: the sum
  over them of the products of the 0/1 values is C(count of true wires, k); len_subs: there are C(|ws|, k) of them;
  mem_subs_len, mem_subs_el: each has length k and uses only wires of ws. This turns C(v, p^i) of a MOD_{p^e} gate
  into a MOD_p sum of AND gates of fan-in p^i (Lucas: AccLucasC.modB_pp_any). Lean 4 core only, proofs by hand,
  no axioms.
-/
import lib.acc.AccGTMono
import lib.acc.AccEsymB

namespace LibAccGTSubs
open LibBinom LibAccGTClust

def appL : List (List Nat) → List (List Nat) → List (List Nat)
  | [], L2 => L2
  | Q :: L1, L2 => Q :: appL L1 L2

def consAll (a : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | Q :: L => (a :: Q) :: consAll a L

/-- the k-element sub-lists of ws. -/
def subs : List Nat → Nat → List (List Nat)
  | [], k => match k with
    | 0 => [[]]
    | _ + 1 => []
  | a :: l, k => match k with
    | 0 => [[]]
    | k + 1 => appL (subs l (k + 1)) (consAll a (subs l k))

def prodB (f : Nat → Bool) : List Nat → Nat
  | [] => 1
  | a :: Q => bv (f a) * prodB f Q

def sumP (f : Nat → Bool) : List (List Nat) → Nat
  | [] => 0
  | Q :: L => prodB f Q + sumP f L

def cntW (f : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: l => bv (f a) + cntW f l

def lenW : List Nat → Nat
  | [] => 0
  | _ :: l => lenW l + 1

theorem sumP_app (f : Nat → Bool) : ∀ L1 L2 : List (List Nat), sumP f (appL L1 L2) = sumP f L1 + sumP f L2
  | [], L2 => (Nat.zero_add _).symm
  | Q :: L1, L2 => by
    show prodB f Q + sumP f (appL L1 L2) = prodB f Q + sumP f L1 + sumP f L2
    rw [sumP_app f L1 L2, Nat.add_assoc]

theorem sumP_cons (f : Nat → Bool) (a : Nat) : ∀ L : List (List Nat), sumP f (consAll a L) = bv (f a) * sumP f L
  | [] => (Nat.mul_zero _).symm
  | Q :: L => by
    show bv (f a) * prodB f Q + sumP f (consAll a L) = bv (f a) * (prodB f Q + sumP f L)
    rw [sumP_cons f a L, Nat.left_distrib]

/-- **the subset sum of products is the binomial coefficient of the count.** -/
theorem subs_count (f : Nat → Bool) : ∀ (ws : List Nat) (k : Nat), sumP f (subs ws k) = C (cntW f ws) k
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => by
    show 1 + 0 = C _ 0
    rw [C_zero_right]
  | a :: l, k + 1 => by
    show sumP f (appL (subs l (k + 1)) (consAll a (subs l k))) = C (bv (f a) + cntW f l) (k + 1)
    rw [sumP_app, sumP_cons, subs_count f l (k + 1), subs_count f l k]
    cases f a with
    | true =>
      show C (cntW f l) (k + 1) + 1 * C (cntW f l) k = C (1 + cntW f l) (k + 1)
      rw [Nat.add_comm 1 (cntW f l), pascal, Nat.one_mul, Nat.add_comm]
    | false =>
      show C (cntW f l) (k + 1) + 0 * C (cntW f l) k = C (0 + cntW f l) (k + 1)
      rw [Nat.zero_mul, Nat.add_zero, Nat.zero_add]

theorem prodB_true : ∀ Q : List Nat, prodB (fun _ => true) Q = 1
  | [] => rfl
  | _ :: Q => by
    show 1 * prodB (fun _ => true) Q = 1
    rw [prodB_true Q]

theorem cntW_true : ∀ ws : List Nat, cntW (fun _ => true) ws = lenW ws
  | [] => rfl
  | _ :: l => by
    show 1 + cntW (fun _ => true) l = lenW l + 1
    rw [cntW_true l, Nat.add_comm]

def lenS : List (List Nat) → Nat
  | [] => 0
  | _ :: L => lenS L + 1

theorem lenS_sumP : ∀ L : List (List Nat), lenS L = sumP (fun _ => true) L
  | [] => rfl
  | Q :: L => by
    show lenS L + 1 = prodB (fun _ => true) Q + sumP (fun _ => true) L
    rw [prodB_true, lenS_sumP L, Nat.add_comm]

/-- **there are C(|ws|, k) sub-lists.** -/
theorem len_subs (ws : List Nat) (k : Nat) : lenS (subs ws k) = C (lenW ws) k := by
  rw [lenS_sumP, subs_count, cntW_true]

theorem mem_appL (Q : List Nat) : ∀ L1 L2 : List (List Nat), Q ∈ appL L1 L2 → Q ∈ L1 ∨ Q ∈ L2
  | [], _, h => Or.inr h
  | Q' :: L1, L2, h => by
    cases h with
    | head => exact Or.inl (List.Mem.head _)
    | tail _ ht =>
      cases mem_appL Q L1 L2 ht with
      | inl h1 => exact Or.inl (List.Mem.tail _ h1)
      | inr h2 => exact Or.inr h2

theorem mem_consAll (a : Nat) (Q : List Nat) : ∀ L : List (List Nat), Q ∈ consAll a L → ∃ Q', Q' ∈ L ∧ Q = a :: Q'
  | [], h => nomatch h
  | Q' :: L, h => by
    cases h with
    | head => exact ⟨Q', List.Mem.head _, rfl⟩
    | tail _ ht =>
      obtain ⟨Q'', h1, h2⟩ := mem_consAll a Q L ht
      exact ⟨Q'', List.Mem.tail _ h1, h2⟩

/-- **each sub-list has length k.** -/
theorem mem_subs_len : ∀ (ws : List Nat) (k : Nat) (Q : List Nat), Q ∈ subs ws k → lenW Q = k
  | [], 0, Q, h => by
    cases h with
    | head => rfl
    | tail _ ht => exact nomatch ht
  | [], _ + 1, _, h => nomatch h
  | _ :: _, 0, Q, h => by
    cases h with
    | head => rfl
    | tail _ ht => exact nomatch ht
  | a :: l, k + 1, Q, h => by
    cases mem_appL Q _ _ h with
    | inl h1 => exact mem_subs_len l (k + 1) Q h1
    | inr h2 =>
      obtain ⟨Q', h3, e⟩ := mem_consAll a Q _ h2
      rw [e]
      exact congrArg Nat.succ (mem_subs_len l k Q' h3)

/-- **each sub-list uses only wires of ws.** -/
theorem mem_subs_el : ∀ (ws : List Nat) (k : Nat) (Q : List Nat), Q ∈ subs ws k → ∀ b, b ∈ Q → b ∈ ws
  | [], 0, Q, h, b, hb => by
    cases h with
    | head => exact nomatch hb
    | tail _ ht => exact nomatch ht
  | [], _ + 1, _, h, _, _ => nomatch h
  | _ :: _, 0, Q, h, b, hb => by
    cases h with
    | head => exact nomatch hb
    | tail _ ht => exact nomatch ht
  | a :: l, k + 1, Q, h, b, hb => by
    cases mem_appL Q _ _ h with
    | inl h1 => exact List.Mem.tail a (mem_subs_el l (k + 1) Q h1 b hb)
    | inr h2 =>
      obtain ⟨Q', h3, e⟩ := mem_consAll a Q _ h2
      rw [e] at hb
      cases hb with
      | head => exact List.Mem.head l
      | tail _ hb' => exact List.Mem.tail a (mem_subs_el l k Q' h3 b hb')

end LibAccGTSubs

#print axioms LibAccGTSubs.sumP_app
#print axioms LibAccGTSubs.sumP_cons
#print axioms LibAccGTSubs.subs_count
#print axioms LibAccGTSubs.prodB_true
#print axioms LibAccGTSubs.cntW_true
#print axioms LibAccGTSubs.lenS_sumP
#print axioms LibAccGTSubs.len_subs
#print axioms LibAccGTSubs.mem_appL
#print axioms LibAccGTSubs.mem_consAll
#print axioms LibAccGTSubs.mem_subs_len
#print axioms LibAccGTSubs.mem_subs_el
