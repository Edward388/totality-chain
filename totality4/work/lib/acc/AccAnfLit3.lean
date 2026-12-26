/-
  lib/acc/AccAnfLit3.lean — T46 shared library (round 1453): MOD_3 over AND gates with negated inputs. An AND gate
  g (positions o = absent, p = positive, n = negated) is over F_3 a signed sum of 2^(negs g) monotone monomials
  (tv_trm). The MOD_3 gate value [P /= 0] = P^2 is then a signed sum over pairs of such terms (tv_pairsT), so the
  function computed by MOD_3 over the gates G has at most (sumPow G)^2 monomials with nonzero F_3 coefficient
  (monos3L_le), and computing OR_n needs (sumPow G)^2 + 1 >= 2^n (or3L_gates), sumPow G = sum of 2^(negs g).
    Tm, tv, sgn, mapT        signed monomial terms and their values
    trm, tv_trm, len_trm     the terms of one gate
    pairsT, tv_pairsT        products of term lists
    cT, ev3_cT, cT_mem       coefficients from a term list
    monos3L_le, or3L_gates   the bounds
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfOr3

namespace LibAccAnfLit3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfCount LibAccAnfLit LibAccAnfIvl LibAccAnfOr LibAccAnfMod3 LibAccAnfOr3

abbrev Tm := Z3 × List Bool

def tv (x : List Bool) : List Tm → Z3
  | [] => .z0
  | t :: T => add3 (mul3 t.1 (b3 (leL t.2 x))) (tv x T)

def sgn : Bool → Z3 → Z3
  | false, c => c
  | true, c => neg3 c

def mapT (s h : Bool) : List Tm → List Tm
  | [] => []
  | t :: T => (sgn s t.1, h :: t.2) :: mapT s h T

def trm : List L3 → List Tm
  | [] => [(.z1, [])]
  | .o :: g => mapT false false (trm g)
  | .p :: g => mapT false true (trm g)
  | .n :: g => mapT false false (trm g) ++ mapT true true (trm g)

theorem tv_app (x : List Bool) : ∀ A B : List Tm, tv x (A ++ B) = add3 (tv x A) (tv x B)
  | [], _ => rfl
  | t :: A, B => by
    show add3 _ (tv x (A ++ B)) = add3 (add3 _ (tv x A)) (tv x B)
    rw [tv_app x A B, add3_assoc]

theorem tv_mapF (s : Bool) (b : Bool) (x : List Bool) : ∀ T : List Tm, tv (b :: x) (mapT s false T) = sgn s (tv x T)
  | [] => by cases s <;> rfl
  | t :: T => by
    show add3 (mul3 (sgn s t.1) (b3 (leL (false :: t.2) (b :: x)))) (tv (b :: x) (mapT s false T)) =
      sgn s (add3 (mul3 t.1 (b3 (leL t.2 x))) (tv x T))
    rw [tv_mapF s b x T]
    have e : leL (false :: t.2) (b :: x) = leL t.2 x := by cases b <;> rfl
    rw [e]
    cases s <;> cases t.1 <;> cases leL t.2 x <;> cases tv x T <;> rfl

theorem tv_mapT (s : Bool) (b : Bool) (x : List Bool) : ∀ T : List Tm, tv (b :: x) (mapT s true T) = mul3 (b3 b) (sgn s (tv x T))
  | [] => by cases s <;> cases b <;> rfl
  | t :: T => by
    show add3 (mul3 (sgn s t.1) (b3 (leL (true :: t.2) (b :: x)))) (tv (b :: x) (mapT s true T)) =
      mul3 (b3 b) (sgn s (add3 (mul3 t.1 (b3 (leL t.2 x))) (tv x T)))
    rw [tv_mapT s b x T]
    have e : leL (true :: t.2) (b :: x) = (b && leL t.2 x) := by cases b <;> rfl
    rw [e]
    cases s <;> cases b <;> cases t.1 <;> cases leL t.2 x <;> cases tv x T <;> rfl

/-- **one gate as signed monotone terms over F_3.** -/
theorem tv_trm : ∀ (g : List L3) (x : List Bool), g.length = x.length → tv x (trm g) = b3 (gv g x)
  | [], [], _ => rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | .o :: g, b :: x, h => by
    show tv (b :: x) (mapT false false (trm g)) = b3 (gv g x)
    rw [tv_mapF, tv_trm g x (Nat.succ.inj h)]; rfl
  | .p :: g, b :: x, h => by
    show tv (b :: x) (mapT false true (trm g)) = b3 (b && gv g x)
    rw [tv_mapT, tv_trm g x (Nat.succ.inj h)]
    cases b <;> cases gv g x <;> rfl
  | .n :: g, b :: x, h => by
    show tv (b :: x) (mapT false false (trm g) ++ mapT true true (trm g)) = b3 ((!b) && gv g x)
    rw [tv_app, tv_mapF, tv_mapT, tv_trm g x (Nat.succ.inj h)]
    cases b <;> cases gv g x <;> rfl

theorem lenT_app : ∀ A B : List Tm, (A ++ B).length = A.length + B.length
  | [], B => (Nat.zero_add _).symm
  | _ :: A, B => by
    show (A ++ B).length + 1 = A.length + 1 + B.length
    rw [lenT_app A B, Nat.succ_add]

theorem len_mapT (s h : Bool) : ∀ T : List Tm, (mapT s h T).length = T.length
  | [] => rfl
  | _ :: T => congrArg Nat.succ (len_mapT s h T)

theorem len_trm : ∀ g : List L3, (trm g).length = 2 ^ negs g
  | [] => rfl
  | .o :: g => (len_mapT false false (trm g)).trans (len_trm g)
  | .p :: g => (len_mapT false true (trm g)).trans (len_trm g)
  | .n :: g => by
    show (mapT false false (trm g) ++ mapT true true (trm g)).length = 2 ^ negs g * 2
    rw [lenT_app, len_mapT, len_mapT, len_trm g]
    generalize 2 ^ negs g = a
    lib_nat

theorem mem_mapT_inv (s h : Bool) (t : Tm) : ∀ T : List Tm, t ∈ mapT s h T → Exists fun u => u ∈ T ∧ t.2 = h :: u.2
  | [], hm => absurd hm List.not_mem_nil
  | u :: T, hm => by
    cases hm with
    | head => exact ⟨u, List.Mem.head T, rfl⟩
    | tail _ hm' =>
      obtain ⟨v, hv, e⟩ := mem_mapT_inv s h t T hm'
      exact ⟨v, List.Mem.tail u hv, e⟩

theorem memT_app_inv (t : Tm) : ∀ A B : List Tm, t ∈ A ++ B → t ∈ A ∨ t ∈ B
  | [], _, hm => Or.inr hm
  | a :: A, B, hm => by
    cases hm with
    | head => exact Or.inl (List.Mem.head A)
    | tail _ hm' =>
      cases memT_app_inv t A B hm' with
      | inl h => exact Or.inl (List.Mem.tail a h)
      | inr h => exact Or.inr h

theorem trm_len : ∀ (g : List L3) (t : Tm), t ∈ trm g → t.2.length = g.length
  | [], t, h => by
    cases h with
    | head => rfl
    | tail _ h' => exact absurd h' List.not_mem_nil
  | .o :: g, t, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false t _ h
    rw [e]; exact congrArg Nat.succ (trm_len g u hu)
  | .p :: g, t, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false true t _ h
    rw [e]; exact congrArg Nat.succ (trm_len g u hu)
  | .n :: g, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv false false t _ h1; rw [e]; exact congrArg Nat.succ (trm_len g u hu)
    | inr h1 => obtain ⟨u, hu, e⟩ := mem_mapT_inv true true t _ h1; rw [e]; exact congrArg Nat.succ (trm_len g u hu)

/-- all terms of a gate list. -/
def allT : List (List L3) → List Tm
  | [] => []
  | g :: G => trm g ++ allT G

/-- number of satisfied gates, mod 3. -/
def cnt3 (x : List Bool) : List (List L3) → Z3
  | [] => .z0
  | g :: G => add3 (b3 (gv g x)) (cnt3 x G)

theorem tv_allT (x : List Bool) : ∀ G : List (List L3), (∀ g, g ∈ G → g.length = x.length) → tv x (allT G) = cnt3 x G
  | [], _ => rfl
  | g :: G, hG => by
    show tv x (trm g ++ allT G) = add3 (b3 (gv g x)) (cnt3 x G)
    rw [tv_app, tv_trm g x (hG g (List.Mem.head G)), tv_allT x G (fun g' h' => hG g' (List.Mem.tail g h'))]

theorem len_allT : ∀ G : List (List L3), (allT G).length = sumPow G
  | [] => rfl
  | g :: G => by
    show (trm g ++ allT G).length = 2 ^ negs g + sumPow G
    rw [lenT_app, len_trm, len_allT G]

theorem allT_len (n : Nat) : ∀ G : List (List L3), (∀ g, g ∈ G → g.length = n) → ∀ t, t ∈ allT G → t.2.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | g :: G, hG, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 => exact (trm_len g t h1).trans (hG g (List.Mem.head G))
    | inr h1 => exact allT_len n G (fun g' h' => hG g' (List.Mem.tail g h')) t h1

def mapP (a : Tm) : List Tm → List Tm
  | [] => []
  | b :: B => (mul3 a.1 b.1, orV a.2 b.2) :: mapP a B

def pairsT (B : List Tm) : List Tm → List Tm
  | [] => []
  | a :: A => mapP a B ++ pairsT B A

theorem mul3_pair (c d : Z3) (l l' : Bool) :
    mul3 (mul3 c d) (b3 (l && l')) = mul3 (mul3 c (b3 l)) (mul3 d (b3 l')) := by
  cases c <;> cases d <;> cases l <;> cases l' <;> rfl

theorem tv_mapP (x : List Bool) (a : Tm) (ha : a.2.length = x.length) : ∀ B : List Tm, (∀ b, b ∈ B → b.2.length = x.length) →
    tv x (mapP a B) = mul3 (mul3 a.1 (b3 (leL a.2 x))) (tv x B)
  | [], _ => by cases a.1 <;> cases leL a.2 x <;> rfl
  | b :: B, hB => by
    show add3 (mul3 (mul3 a.1 b.1) (b3 (leL (orV a.2 b.2) x))) (tv x (mapP a B)) =
      mul3 (mul3 a.1 (b3 (leL a.2 x))) (add3 (mul3 b.1 (b3 (leL b.2 x))) (tv x B))
    rw [tv_mapP x a ha B (fun b' h' => hB b' (List.Mem.tail b h')), mul_add3,
      ← le_or x a.2 b.2 ha (hB b (List.Mem.head B)), mul3_pair]

theorem tv_pairsT (x : List Bool) (B : List Tm) (hB : ∀ b, b ∈ B → b.2.length = x.length) :
    ∀ A : List Tm, (∀ a, a ∈ A → a.2.length = x.length) → tv x (pairsT B A) = mul3 (tv x A) (tv x B)
  | [], _ => rfl
  | a :: A, hA => by
    show tv x (mapP a B ++ pairsT B A) = mul3 (add3 (mul3 a.1 (b3 (leL a.2 x))) (tv x A)) (tv x B)
    rw [tv_app, tv_mapP x a (hA a (List.Mem.head A)) B hB, tv_pairsT x B hB A (fun a' h' => hA a' (List.Mem.tail a h')),
      mul_add3r]

theorem len_mapP (a : Tm) : ∀ B : List Tm, (mapP a B).length = B.length
  | [] => rfl
  | _ :: B => congrArg Nat.succ (len_mapP a B)

theorem len_pairsT (B : List Tm) : ∀ A : List Tm, (pairsT B A).length = A.length * B.length
  | [] => (Nat.zero_mul _).symm
  | a :: A => by
    show (mapP a B ++ pairsT B A).length = (A.length + 1) * B.length
    rw [lenT_app, len_mapP, len_pairsT B A, Nat.succ_mul, Nat.add_comm]

theorem mapP_len (n : Nat) (a : Tm) (ha : a.2.length = n) : ∀ B : List Tm, (∀ b, b ∈ B → b.2.length = n) →
    ∀ t, t ∈ mapP a B → t.2.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: B, hB, t, h => by
    cases h with
    | head => show (orV a.2 b.2).length = n; rw [len_orV a.2 b.2 (ha.trans (hB b (List.Mem.head B)).symm)]; exact ha
    | tail _ h' => exact mapP_len n a ha B (fun b' hb => hB b' (List.Mem.tail b hb)) t h'

theorem pairsT_len (n : Nat) (B : List Tm) (hB : ∀ b, b ∈ B → b.2.length = n) : ∀ A : List Tm,
    (∀ a, a ∈ A → a.2.length = n) → ∀ t, t ∈ pairsT B A → t.2.length = n
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: A, hA, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 => exact mapP_len n a (hA a (List.Mem.head A)) B hB t h1
    | inr h1 => exact pairsT_len n B hB A (fun a' h' => hA a' (List.Mem.tail a h')) t h1

/-- coefficients read from a term list. -/
def cT (T : List Tm) (S : List Bool) : Z3 :=
  match T with
  | [] => .z0
  | t :: T' => add3 (mul3 t.1 (ind3 t.2 S)) (cT T' S)

theorem vals3_scale (c : Z3) (f : List Bool → Z3) : ∀ A : List (List Bool),
    sum3 (vals3 (fun S => mul3 c (f S)) A) = mul3 c (sum3 (vals3 f A))
  | [] => by cases c <;> rfl
  | s :: A => by
    show add3 (mul3 c (f s)) (sum3 (vals3 (fun S => mul3 c (f S)) A)) = mul3 c (add3 (f s) (sum3 (vals3 f A)))
    rw [vals3_scale c f A, mul_add3]

theorem ev3_cT (x : List Bool) : ∀ T : List Tm, (∀ t, t ∈ T → t.2.length = x.length) → ev3 (cT T) x = tv x T
  | [], _ => vals3_zero (subs x)
  | t :: T, hT => by
    show sum3 (vals3 (fun S => add3 (mul3 t.1 (ind3 t.2 S)) (cT T S)) (subs x)) = add3 (mul3 t.1 (b3 (leL t.2 x))) (tv x T)
    rw [vals3_add, vals3_scale]
    show add3 (mul3 t.1 (ev3 (ind3 t.2) x)) (ev3 (cT T) x) = _
    rw [ind3_one x t.2 (hT t (List.Mem.head T)), ev3_cT x T (fun t' h' => hT t' (List.Mem.tail t h'))]

def monosT : List Tm → List (List Bool)
  | [] => []
  | t :: T => t.2 :: monosT T

theorem len_monosT : ∀ T : List Tm, (monosT T).length = T.length
  | [] => rfl
  | _ :: T => congrArg Nat.succ (len_monosT T)

theorem cT_mem (S : List Bool) : ∀ T : List Tm, cT T S ≠ .z0 → S ∈ monosT T
  | [], h => absurd rfl h
  | t :: T, h => by
    cases e : beqL S t.2 with
    | true => rw [beqL_eq S t.2 e]; exact List.Mem.head _
    | false =>
      have h' : cT T S ≠ .z0 := fun hz => h (by
        show add3 (mul3 t.1 (b3 (beqL S t.2))) (cT T S) = .z0
        rw [e, hz]; cases t.1 <;> rfl)
      exact List.Mem.tail _ (cT_mem S T h')

/-- **MOD_3 over AND gates with negations: at most (sum 2^negs)^2 monomials with nonzero F_3 coefficient.** -/
theorem monos3L_le (n : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (c : List Bool → Z3)
    (hc : ∀ x : List Bool, x.length = n → b3 (nz3 (cnt3 x G)) = ev3 c x) (L : List (List Bool)) (hD : Dist L)
    (hL : ∀ S, S ∈ L → S.length = n ∧ c S ≠ .z0) : L.length ≤ sumPow G * sumPow G := by
  rw [← len_allT G, ← len_pairsT, ← len_monosT]
  have hA := allT_len n G hG
  have hP := pairsT_len n (allT G) hA (allT G) hA
  refine sub_len L _ hD (fun S hS => ?_)
  have e := anf3_unique n (cT (pairsT (allT G) (allT G))) c (fun x hx => by
    have hA' : ∀ t, t ∈ allT G → t.2.length = x.length := fun t ht => (hA t ht).trans hx.symm
    rw [ev3_cT x _ (fun t ht => (hP t ht).trans hx.symm), tv_pairsT x (allT G) hA' (allT G) hA',
      tv_allT x G (fun g hg => (hG g hg).trans hx.symm), sq_nz]
    exact hc x hx) S (hL S hS).1
  exact cT_mem S _ (fun hz => (hL S hS).2 (e.symm.trans hz))

/-- **OR_n under MOD_3 over AND gates with negations: (sum 2^negs)^2 + 1 >= 2^n.** -/
theorem or3L_gates (n : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n)
    (hc : ∀ x : List Bool, x.length = n → nz3 (cnt3 x G) = orL x) : 2 ^ n ≤ sumPow G * sumPow G + 1 := by
  rw [← len_nz n]
  exact Nat.succ_le_succ (monos3L_le n G hG co (fun x hx => by rw [hc x hx, ev3_co]) (nzV n) (dist_nz n)
    (fun S hS => ⟨(nz_prop n S hS).1, co_nz S (nz_prop n S hS).2⟩))

end LibAccAnfLit3

#print axioms LibAccAnfLit3.tv_app
#print axioms LibAccAnfLit3.tv_mapF
#print axioms LibAccAnfLit3.tv_mapT
#print axioms LibAccAnfLit3.tv_trm
#print axioms LibAccAnfLit3.lenT_app
#print axioms LibAccAnfLit3.len_mapT
#print axioms LibAccAnfLit3.len_trm
#print axioms LibAccAnfLit3.mem_mapT_inv
#print axioms LibAccAnfLit3.memT_app_inv
#print axioms LibAccAnfLit3.trm_len
#print axioms LibAccAnfLit3.tv_allT
#print axioms LibAccAnfLit3.len_allT
#print axioms LibAccAnfLit3.allT_len
#print axioms LibAccAnfLit3.mul3_pair
#print axioms LibAccAnfLit3.tv_mapP
#print axioms LibAccAnfLit3.tv_pairsT
#print axioms LibAccAnfLit3.len_mapP
#print axioms LibAccAnfLit3.len_pairsT
#print axioms LibAccAnfLit3.mapP_len
#print axioms LibAccAnfLit3.pairsT_len
#print axioms LibAccAnfLit3.vals3_scale
#print axioms LibAccAnfLit3.ev3_cT
#print axioms LibAccAnfLit3.len_monosT
#print axioms LibAccAnfLit3.cT_mem
#print axioms LibAccAnfLit3.monos3L_le
#print axioms LibAccAnfLit3.or3L_gates
