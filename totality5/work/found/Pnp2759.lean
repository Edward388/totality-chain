/-
  T330 piece 2759. found/Pnp2759 -- H67 path (i), piece K6f-21d1: search from a prefix oracle.
  P is an oracle on prefixes: for every prefix u of length at most L, P u = true exactly when some string w of length
  L extending u satisfies Q. The greedy search srch P m u adds m bits, each time false when u ++ [false] still extends
  to a solution and true otherwise. If P u = true and |u| + m = L, the result has length L and satisfies Q (srch_ok).
  So when the oracle is a P/poly circuit for the prefix-extension language, L oracle calls find a witness; this is
  the search step of the fill point (Pnp2758.good_setW1, V0 = toV L w).
    * Ext, srch, app_nil, len_cons1, ext_nil, ext_step, srch_len, srch_ok.
  CIC dependence: none.
-/
import found.Pnp2758
namespace Found.Pnp2759
set_option autoImplicit false

/-- w has length L, extends u, and satisfies Q. -/
def Ext (L : Nat) (Q : List Bool -> Prop) (u : List Bool) : Prop :=
  Exists fun v : List Bool => (u ++ v).length = L /\ Q (u ++ v)

/-- Greedy search: m more bits after u. -/
def srch (P : List Bool -> Bool) : Nat -> List Bool -> List Bool
  | 0, u => u
  | m + 1, u => srch P m (u ++ [cond (P (u ++ [false])) false true])

theorem app_nil : forall u : List Bool, u ++ [] = u
  | [] => rfl
  | b :: u => congrArg (List.cons b) (app_nil u)

theorem len_cons1 (u : List Bool) (b : Bool) : (u ++ [b]).length = u.length + 1 := Found.Pnp2557.len_app u [b]

theorem ext_nil (L : Nat) (Q : List Bool -> Prop) (u : List Bool) (hu : u.length = L) (h : Ext L Q u) : Q u := by
  obtain ⟨v, hl, hq⟩ := h
  cases v with
  | nil =>
    rw [app_nil] at hq
    exact hq
  | cons b v' =>
    rw [Found.Pnp2557.len_app, hu] at hl
    have hlt : L < L + (b :: v').length := Nat.lt_succ_of_le (Nat.le_add_right L v'.length)
    rw [hl] at hlt
    exact absurd hlt (Nat.lt_irrefl L)

theorem ext_step (L : Nat) (Q : List Bool -> Prop) (P : List Bool -> Bool)
    (hP' : forall u, u.length ≤ L -> Ext L Q u -> P u = true)
    (u : List Bool) (hu : u.length + 1 ≤ L) (h : Ext L Q u) :
    P (u ++ [cond (P (u ++ [false])) false true]) = true := by
  have hl1 : (u ++ [false]).length ≤ L := by rw [len_cons1]; exact hu
  have hl2 : (u ++ [true]).length ≤ L := by rw [len_cons1]; exact hu
  cases e : P (u ++ [false]) with
  | true => exact e
  | false =>
    show P (u ++ [true]) = true
    apply hP' _ hl2
    obtain ⟨v, hl, hq⟩ := h
    cases v with
    | nil =>
      rw [app_nil] at hl
      rw [hl] at hu
      exact absurd hu (Nat.lt_irrefl L)
    | cons b v' =>
      cases b with
      | true =>
        refine ⟨v', ?_, ?_⟩
        · rw [Found.Owf140.app_assoc']; exact hl
        · rw [Found.Owf140.app_assoc']; exact hq
      | false =>
        have hx : P (u ++ [false]) = true := hP' _ hl1 ⟨v', by rw [Found.Owf140.app_assoc']; exact hl, by rw [Found.Owf140.app_assoc']; exact hq⟩
        rw [e] at hx
        cases hx

theorem srch_len (P : List Bool -> Bool) : forall (m : Nat) (u : List Bool), (srch P m u).length = u.length + m
  | 0, _ => rfl
  | m + 1, u => by
    show (srch P m (u ++ [cond (P (u ++ [false])) false true])).length = u.length + (m + 1)
    rw [srch_len P m, len_cons1, Nat.add_assoc, Nat.add_comm 1 m]

/-- **The greedy search finds a solution.** -/
theorem srch_ok (L : Nat) (Q : List Bool -> Prop) (P : List Bool -> Bool)
    (hP : forall u, u.length ≤ L -> P u = true -> Ext L Q u)
    (hP' : forall u, u.length ≤ L -> Ext L Q u -> P u = true) :
    forall (m : Nat) (u : List Bool), u.length + m = L -> P u = true -> Q (srch P m u)
  | 0, u, hm, hu => ext_nil L Q u hm (hP u (by rw [<- hm]; exact Nat.le_refl _) hu)
  | m + 1, u, hm, hu => by
    show Q (srch P m (u ++ [cond (P (u ++ [false])) false true]))
    have hle : u.length + 1 ≤ L := by rw [<- hm]; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) _
    apply srch_ok L Q P hP hP' m
    · rw [len_cons1, Nat.add_assoc, Nat.add_comm 1 m]; exact hm
    · exact ext_step L Q P hP' u hle (hP u (Nat.le_trans (Nat.le_succ _) hle) hu)

end Found.Pnp2759

#print axioms Found.Pnp2759.app_nil
#print axioms Found.Pnp2759.len_cons1
#print axioms Found.Pnp2759.ext_nil
#print axioms Found.Pnp2759.ext_step
#print axioms Found.Pnp2759.srch_len
#print axioms Found.Pnp2759.srch_ok
