/-
  lib/acc/AccAnfDeg3.lean — T46 shared library (round 1454): a degree bound for MOD_3 over AND gates (any literals).
  Over F_3 parity of n bits is the sum of all nonempty monomials (ev3_par), and OR_n has every nonempty monomial too
  (AccAnfOr3.co_nz). A MOD_3 gate over AND gates of fan-in at most d is P^2, whose monomials have at most d + d
  variables (pairsT_deg). By uniqueness of the F_3 normal form the full monomial must occur, so computing parity or
  OR on n inputs needs n <= 2d (par3_deg, or3_deg), whatever the number of gates.
    ones, fanin, trm_deg, ones_orV, allT_deg, pairsT_deg
    parL, cPar, ev3_one, ev3_par
    full, full_mem, par3_deg, or3_deg
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccAnfLit3

namespace LibAccAnfDeg3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfLit LibAccAnfOr LibAccAnfMod3 LibAccAnfOr3 LibAccAnfLit3

def ones : List Bool → Nat
  | [] => 0
  | false :: S => ones S
  | true :: S => ones S + 1

def fanin : List L3 → Nat
  | [] => 0
  | .o :: g => fanin g
  | .p :: g => fanin g + 1
  | .n :: g => fanin g + 1

theorem trm_deg : ∀ (g : List L3) (t : Tm), t ∈ trm g → ones t.2 ≤ fanin g
  | [], t, h => by
    cases h with
    | head => exact Nat.le_refl 0
    | tail _ h' => exact absurd h' List.not_mem_nil
  | .o :: g, t, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false false t _ h
    rw [e]; exact trm_deg g u hu
  | .p :: g, t, h => by
    obtain ⟨u, hu, e⟩ := mem_mapT_inv false true t _ h
    rw [e]; exact Nat.succ_le_succ (trm_deg g u hu)
  | .n :: g, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 =>
      obtain ⟨u, hu, e⟩ := mem_mapT_inv false false t _ h1
      rw [e]; exact Nat.le_succ_of_le (trm_deg g u hu)
    | inr h1 =>
      obtain ⟨u, hu, e⟩ := mem_mapT_inv true true t _ h1
      rw [e]; exact Nat.succ_le_succ (trm_deg g u hu)

theorem ones_orV : ∀ a b : List Bool, ones (orV a b) ≤ ones a + ones b
  | [], [] => Nat.le_refl 0
  | [], _ :: _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | false :: a, false :: b => ones_orV a b
  | false :: a, true :: b => Nat.succ_le_succ (ones_orV a b)
  | true :: a, false :: b => by
    show ones (orV a b) + 1 ≤ ones a + 1 + ones b
    rw [Nat.succ_add]; exact Nat.succ_le_succ (ones_orV a b)
  | true :: a, true :: b => by
    show ones (orV a b) + 1 ≤ ones a + 1 + (ones b + 1)
    rw [Nat.succ_add]
    exact Nat.succ_le_succ (Nat.le_trans (ones_orV a b) (Nat.le_succ _))

theorem allT_deg (d : Nat) : ∀ G : List (List L3), (∀ g, g ∈ G → fanin g ≤ d) → ∀ t, t ∈ allT G → ones t.2 ≤ d
  | [], _, _, h => absurd h List.not_mem_nil
  | g :: G, hG, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 => exact Nat.le_trans (trm_deg g t h1) (hG g (List.Mem.head G))
    | inr h1 => exact allT_deg d G (fun g' h' => hG g' (List.Mem.tail g h')) t h1

theorem mapP_deg (d e : Nat) (a : Tm) (ha : ones a.2 ≤ d) : ∀ B : List Tm, (∀ b, b ∈ B → ones b.2 ≤ e) →
    ∀ t, t ∈ mapP a B → ones t.2 ≤ d + e
  | [], _, _, h => absurd h List.not_mem_nil
  | b :: B, hB, t, h => by
    cases h with
    | head => exact Nat.le_trans (ones_orV a.2 b.2) (Nat.add_le_add ha (hB b (List.Mem.head B)))
    | tail _ h' => exact mapP_deg d e a ha B (fun b' hb => hB b' (List.Mem.tail b hb)) t h'

theorem pairsT_deg (d e : Nat) (B : List Tm) (hB : ∀ b, b ∈ B → ones b.2 ≤ e) : ∀ A : List Tm,
    (∀ a, a ∈ A → ones a.2 ≤ d) → ∀ t, t ∈ pairsT B A → ones t.2 ≤ d + e
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: A, hA, t, h => by
    cases memT_app_inv t _ _ h with
    | inl h1 => exact mapP_deg d e a (hA a (List.Mem.head A)) B hB t h1
    | inr h1 => exact pairsT_deg d e B hB A (fun a' h' => hA a' (List.Mem.tail a h')) t h1

theorem monosT_inv (S : List Bool) : ∀ T : List Tm, S ∈ monosT T → Exists fun t => t ∈ T ∧ t.2 = S
  | [], h => absurd h List.not_mem_nil
  | t :: T, h => by
    cases h with
    | head => exact ⟨t, List.Mem.head T, rfl⟩
    | tail _ h' =>
      obtain ⟨u, hu, e⟩ := monosT_inv S T h'
      exact ⟨u, List.Mem.tail t hu, e⟩

def parL : List Bool → Bool
  | [] => false
  | b :: x => xb b (parL x)

def cPar (S : List Bool) : Z3 := b3 (orL S)

theorem ev3_one : ∀ x : List Bool, ev3 (fun _ => .z1) x = add3 .z1 (b3 (parL x))
  | [] => rfl
  | false :: x => by rw [ev3_false]; exact ev3_one x
  | true :: x => by
    rw [ev3_true]
    show add3 (ev3 (fun _ => .z1) x) (ev3 (fun _ => .z1) x) = add3 .z1 (b3 (xb true (parL x)))
    rw [ev3_one x]
    cases parL x <;> rfl

/-- **parity over F_3 is the sum of all nonempty monomials.** -/
theorem ev3_par : ∀ x : List Bool, ev3 cPar x = b3 (parL x)
  | [] => rfl
  | false :: x => by rw [ev3_false]; exact ev3_par x
  | true :: x => by
    rw [ev3_true]
    show add3 (ev3 cPar x) (ev3 (fun _ => .z1) x) = b3 (xb true (parL x))
    rw [ev3_par x, ev3_one x]
    cases parL x <;> rfl

def full : Nat → List Bool
  | 0 => []
  | n + 1 => true :: full n

theorem len_full : ∀ n, (full n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_full n)

theorem ones_full : ∀ n, ones (full n) = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (ones_full n)

/-- the full monomial occurs among the pair terms when its coefficient is nonzero. -/
theorem full_deg (n d : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (hF : ∀ g, g ∈ G → fanin g ≤ d)
    (c : List Bool → Z3) (hc : ∀ x : List Bool, x.length = n → b3 (nz3 (cnt3 x G)) = ev3 c x)
    (hS : c (full n) ≠ .z0) : n ≤ d + d := by
  have hA := allT_len n G hG
  have hP := pairsT_len n (allT G) hA (allT G) hA
  have e := anf3_unique n (cT (pairsT (allT G) (allT G))) c (fun x hx => by
    have hA' : ∀ t, t ∈ allT G → t.2.length = x.length := fun t ht => (hA t ht).trans hx.symm
    rw [ev3_cT x _ (fun t ht => (hP t ht).trans hx.symm), tv_pairsT x (allT G) hA' (allT G) hA',
      tv_allT x G (fun g hg => (hG g hg).trans hx.symm), sq_nz]
    exact hc x hx) (full n) (len_full n)
  obtain ⟨t, ht, et⟩ := monosT_inv _ _ (cT_mem (full n) _ (fun hz => hS (e.symm.trans hz)))
  have hd := pairsT_deg d d (allT G) (allT_deg d G hF) (allT G) (allT_deg d G hF) t ht
  rw [et, ones_full] at hd
  exact hd

theorem orL_full : ∀ n, orL (full (n + 1)) = true := fun _ => rfl

/-- **MOD_3 over AND gates of fan-in <= d computing parity of n bits: n <= 2d.** -/
theorem par3_deg (n d : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (hF : ∀ g, g ∈ G → fanin g ≤ d)
    (hc : ∀ x : List Bool, x.length = n → nz3 (cnt3 x G) = parL x) : n ≤ d + d := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact full_deg (k + 1) d G hG hF cPar (fun x hx => by rw [hc x hx, ev3_par]) (fun h => Z3.noConfusion h)

/-- **MOD_3 over AND gates of fan-in <= d computing OR of n bits: n <= 2d.** -/
theorem or3_deg (n d : Nat) (G : List (List L3)) (hG : ∀ g, g ∈ G → g.length = n) (hF : ∀ g, g ∈ G → fanin g ≤ d)
    (hc : ∀ x : List Bool, x.length = n → nz3 (cnt3 x G) = orL x) : n ≤ d + d := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ k =>
    exact full_deg (k + 1) d G hG hF co (fun x hx => by rw [hc x hx, ev3_co]) (co_nz _ (orL_full k))

end LibAccAnfDeg3

#print axioms LibAccAnfDeg3.trm_deg
#print axioms LibAccAnfDeg3.ones_orV
#print axioms LibAccAnfDeg3.allT_deg
#print axioms LibAccAnfDeg3.mapP_deg
#print axioms LibAccAnfDeg3.pairsT_deg
#print axioms LibAccAnfDeg3.monosT_inv
#print axioms LibAccAnfDeg3.ev3_one
#print axioms LibAccAnfDeg3.ev3_par
#print axioms LibAccAnfDeg3.len_full
#print axioms LibAccAnfDeg3.ones_full
#print axioms LibAccAnfDeg3.full_deg
#print axioms LibAccAnfDeg3.orL_full
#print axioms LibAccAnfDeg3.par3_deg
#print axioms LibAccAnfDeg3.or3_deg
