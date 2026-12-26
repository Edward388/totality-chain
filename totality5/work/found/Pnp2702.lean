/-
  T330 piece 2702. found/Pnp2702 -- H67 path (i), piece K6f-7: the counter circuit.
  The rounds compare a count of hit answers with a threshold. countC K S ans M appends rows 0..M of S cells each
  after K wires: cell (i, j) of row i says that at least j of the answers 0..i-1 are on; cell (i+1, j+1) is
  (answer i and cell (i, j)) or cell (i, j+1), reading only the answer formulas (below K) and the previous row. The
  invariant (rows_val) gives: the wires keep the first K values, and the wire K + i S + j carries
  Nat.ble j (cntA a i), where a i is the value of answer i. So the wire K + M S + j says that at least j answers are
  on (count_val), and the rows cost at most (M + 1) * (3 * S) (size_rows).
    * cntA, upto, cellF, row0, rowF, rowsF, len_upto, rdW_upto, ble_step, ix_lt, ix_next, len_mapL_upto, row_val0,
      rows_val, count_val, size_upto, size_rows.
  CIC dependence: none.
-/
import found.Pnp2700
import found.Pnp2691
namespace Found.Pnp2702
set_option autoImplicit false
open Found.Pnp314 (FmV evV gatesV)
open Found.Pnp679 (Circ rdW rdV accC sizeC)
open Found.Pnp2512 (mapL)
open Found.Pnp2696 (V RB)

/-- The number of answers on among 0..i-1. -/
def cntA (a : Nat -> Bool) : Nat -> Nat
  | 0 => 0
  | i + 1 => cntA a i + cond (a i) 1 0

/-- The indices 0..n-1 in order. -/
def upto : Nat -> List Nat
  | 0 => []
  | n + 1 => upto n ++ [n]

/-- Cell (i+1, j) of the counter, reading row i (which starts at wire K + i S). -/
def cellF (K S i : Nat) (ans : Nat -> V) : Nat -> V
  | 0 => FmV.cst true
  | j + 1 => FmV.or (FmV.and (ans i) (FmV.var (.inr (K + i * S + j)))) (FmV.var (.inr (K + i * S + (j + 1))))

def row0 (S : Nat) : List V := mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto S)

def rowF (K S i : Nat) (ans : Nat -> V) : List V := mapL (cellF K S i ans) (upto S)

/-- Rows 0..M. -/
def rowsF (K S : Nat) (ans : Nat -> V) : Nat -> List V
  | 0 => row0 S
  | i + 1 => rowsF K S ans i ++ rowF K S i ans

theorem len_mapL_upto {B : Type} (g : Nat -> B) : forall n, (mapL g (upto n)).length = n
  | 0 => rfl
  | n + 1 => by
    show (mapL g (upto n ++ [n])).length = n + 1
    rw [Found.Pnp2694.mapL_app, Found.Pnp2621.len_app', len_mapL_upto g n]
    rfl

theorem rdW_upto (g : Nat -> Bool) : forall n j, j < n -> rdW (mapL g (upto n)) j = g j
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, j, h => by
    show rdW (mapL g (upto n ++ [n])) j = g j
    rw [Found.Pnp2694.mapL_app]
    cases Nat.lt_or_ge j n with
    | inl hl =>
      rw [Found.Pnp679.nthW_app _ _ j (by rw [len_mapL_upto]; exact hl)]
      exact rdW_upto g n j hl
    | inr hg =>
      have e : j = n := Nat.le_antisymm (Nat.le_of_lt_succ h) hg
      rw [e]
      have e2 : (mapL g (upto n)).length = n := len_mapL_upto g n
      have := Found.Pnp2596.rdW_app_len (mapL g (upto n)) (g n)
      rw [e2] at this
      exact this

theorem ble_step (b : Bool) (j c : Nat) :
    (b && Nat.ble j c || Nat.ble (j + 1) c) = Nat.ble (j + 1) (c + cond b 1 0) := by
  cases b with
  | false => rfl
  | true =>
    show (Nat.ble j c || Nat.ble (j + 1) c) = Nat.ble j c
    cases e : Nat.ble (j + 1) c with
    | false => cases Nat.ble j c <;> rfl
    | true =>
      rw [Nat.ble_eq_true_of_le (Nat.le_of_succ_le (Nat.le_of_ble_eq_true e))]
      rfl

theorem ix_lt (K S i j : Nat) (h : j < S) : K + i * S + j < K + (i + 1) * S := by
  have e : K + (i + 1) * S = K + i * S + S := by lib_nat
  rw [e]
  exact Nat.add_lt_add_left h _

theorem ix_le (K S i : Nat) : K + i * S ≤ K + (i + 1) * S := by
  have e : K + (i + 1) * S = K + i * S + S := by lib_nat
  rw [e]
  exact Nat.le_add_right _ _

section
variable (x : Nat -> Bool) (vs0 : List Bool) (K S : Nat) (ans : Nat -> V)

/-- The rows' invariant. -/
def Inv (M : Nat) (R : List Bool) : Prop :=
  (Exists fun rest => R = vs0 ++ rest) /\ R.length = K + (M + 1) * S /\
    forall i, i ≤ M -> forall j, j < S -> rdW R (K + i * S + j) = Nat.ble j (cntA (fun i' => evV (rdV x vs0) (ans i')) i)

theorem rows_val (hK : vs0.length = K) (hans : forall i, RB K (ans i)) :
    forall M, Inv x vs0 K S ans M (accC x vs0 (rowsF K S ans M))
  | 0 => by
    have hr : forall f, List.Mem f (row0 S) -> RB vs0.length f := by
      intro f hf
      have key : forall n f, List.Mem f (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto n)) -> RB vs0.length f := by
        intro n
        induction n with
        | zero => intro f h; exact nomatch h
        | succ n ih =>
          intro f h
          have h' : List.Mem f (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto n) ++ [FmV.cst (Nat.ble n 0)]) := by
            have := h; unfold upto at this; rw [Found.Pnp2694.mapL_app] at this; exact this
          cases Found.Pnp2691.mem_app_inv _ _ _ h' with
          | inl hl => exact ih f hl
          | inr hr => cases hr with
            | head => exact True.intro
            | tail _ h'' => exact nomatch h''
      exact key S f hf
    show Inv x vs0 K S ans 0 (accC x vs0 (row0 S))
    rw [Found.Pnp2696.acc_flat x vs0 (row0 S) hr]
    refine ⟨⟨_, rfl⟩, ?_, ?_⟩
    · rw [Found.Pnp2621.len_app', hK]
      rw [Found.Pnp2694.len_mapL]
      unfold row0
      rw [len_mapL_upto, Nat.zero_add, Nat.one_mul]
    · intro i hi j hj
      have e0 : i = 0 := Nat.le_antisymm hi (Nat.zero_le _)
      rw [e0]
      have e1 : K + 0 * S + j = vs0.length + j := by rw [hK, Nat.zero_mul, Nat.add_zero]
      rw [e1, Found.Pnp2317.rdW_app_len]
      unfold row0
      have e2 : mapL (evV (rdV x vs0)) (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto S)) =
          mapL (fun j => Nat.ble j 0) (upto S) := by
        have key : forall l : List Nat, mapL (evV (rdV x vs0)) (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) l) =
            mapL (fun j => Nat.ble j 0) l := by
          intro l
          induction l with
          | nil => rfl
          | cons a l ih => exact congrArg (Nat.ble a 0 :: ·) ih
        exact key (upto S)
      rw [e2, rdW_upto _ S j hj]
      rfl
  | M + 1 => by
    have ih := rows_val hK hans M
    obtain ⟨⟨rest, hR⟩, hlen, hval⟩ := ih
    show Inv x vs0 K S ans (M + 1) (accC x vs0 (rowsF K S ans M ++ rowF K S M ans))
    rw [Found.Pnp679.accC_app]
    generalize hRR : accC x vs0 (rowsF K S ans M) = R at hR hlen hval
    have hrb : forall f, List.Mem f (rowF K S M ans) -> RB R.length f := by
      intro f hf
      have key : forall n, n ≤ S -> forall f, List.Mem f (mapL (cellF K S M ans) (upto n)) -> RB R.length f := by
        intro n
        induction n with
        | zero => intro _ f h; exact nomatch h
        | succ n ih' =>
          intro hn f h
          have h' : List.Mem f (mapL (cellF K S M ans) (upto n) ++ [cellF K S M ans n]) := by
            have := h; unfold upto at this; rw [Found.Pnp2694.mapL_app] at this; exact this
          cases Found.Pnp2691.mem_app_inv _ _ _ h' with
          | inl hl => exact ih' (Nat.le_of_succ_le hn) f hl
          | inr hr => cases hr with
            | tail _ h'' => exact nomatch h''
            | head =>
              cases n with
              | zero => exact True.intro
              | succ j =>
                have hKR : K ≤ R.length := by rw [hlen]; exact Nat.le_add_right _ _
                refine ⟨⟨Found.Pnp2696.rb_ext K R.length hKR (ans M) (hans M), ?_⟩, ?_⟩
                · show K + M * S + j < R.length
                  rw [hlen]; exact ix_lt K S M j (Nat.lt_of_succ_lt hn)
                · show K + M * S + (j + 1) < R.length
                  rw [hlen]; exact ix_lt K S M (j + 1) hn
      exact key S (Nat.le_refl S) f hf
    rw [Found.Pnp2696.acc_flat x R (rowF K S M ans) hrb]
    have hlr : (mapL (evV (rdV x R)) (rowF K S M ans)).length = S := by
      rw [Found.Pnp2694.len_mapL]; exact len_mapL_upto _ S
    refine ⟨⟨rest ++ mapL (evV (rdV x R)) (rowF K S M ans), by rw [hR, Found.Owf140.app_assoc']⟩, ?_, ?_⟩
    · rw [Found.Pnp2621.len_app', hlen, hlr]
      show K + (M + 1) * S + S = K + (M + 1 + 1) * S
      generalize M + 1 = P
      lib_nat
    · intro i hi j hj
      cases Nat.lt_or_ge i (M + 1) with
      | inl hl =>
        have hlt : K + i * S + j < R.length := by
          rw [hlen]
          exact Nat.lt_of_lt_of_le (ix_lt K S i j hj) (by
            have e : K + (M + 1) * S = K + (M + 1) * S := rfl
            have hle : (i + 1) * S ≤ (M + 1) * S := Nat.mul_le_mul_right S hl
            exact Nat.add_le_add_left hle K)
        rw [Found.Pnp679.nthW_app _ _ _ hlt]
        exact hval i (Nat.le_of_lt_succ hl) j hj
      | inr hg =>
        have ei : i = M + 1 := Nat.le_antisymm hi hg
        rw [ei]
        have e1 : K + (M + 1) * S + j = R.length + j := by rw [hlen]
        rw [e1, Found.Pnp2317.rdW_app_len]
        unfold rowF
        have e2 : mapL (evV (rdV x R)) (mapL (cellF K S M ans) (upto S)) =
            mapL (fun j => evV (rdV x R) (cellF K S M ans j)) (upto S) := by
          have key : forall l : List Nat, mapL (evV (rdV x R)) (mapL (cellF K S M ans) l) =
              mapL (fun j => evV (rdV x R) (cellF K S M ans j)) l := by
            intro l
            induction l with
            | nil => rfl
            | cons a l ih => exact congrArg (_ :: ·) ih
          exact key (upto S)
        rw [e2, rdW_upto _ S j hj]
        cases j with
        | zero => rfl
        | succ j' =>
          show (evV (rdV x R) (ans M) && rdW R (K + M * S + j') || rdW R (K + M * S + (j' + 1))) = _
          have ha : evV (rdV x R) (ans M) = evV (rdV x vs0) (ans M) := by
            rw [hR]
            exact Found.Pnp2696.ev_ext x vs0 rest (ans M) (by rw [hK]; exact hans M)
          rw [ha, hval M (Nat.le_refl M) j' (Nat.lt_of_succ_lt hj), hval M (Nat.le_refl M) (j' + 1) hj]
          exact ble_step _ _ _
end

/-- **The counter's wires.** -/
theorem count_val (x : Nat -> Bool) (vs0 : List Bool) (K S : Nat) (ans : Nat -> V) (hK : vs0.length = K)
    (hans : forall i, RB K (ans i)) (M j : Nat) (hj : j < S) :
    rdW (accC x vs0 (rowsF K S ans M)) (K + M * S + j) = Nat.ble j (cntA (fun i => evV (rdV x vs0) (ans i)) M) :=
  (rows_val x vs0 K S ans hK hans M).2.2 M (Nat.le_refl M) j hj

theorem size_cell (K S i : Nat) (ans : Nat -> V) (hz : forall i, gatesV (ans i) = 0) : forall j, gatesV (cellF K S i ans j) + 1 ≤ 3
  | 0 => Nat.le_succ_of_le (Nat.le_succ 1)
  | j + 1 => by
    show gatesV (ans i) + 0 + 1 + 0 + 1 + 1 ≤ 3
    rw [hz i]
    exact Nat.le_refl 3

theorem size_upto (K S i : Nat) (ans : Nat -> V) (hz : forall i, gatesV (ans i) = 0) :
    forall n, sizeC (mapL (cellF K S i ans) (upto n)) ≤ 3 * n
  | 0 => Nat.zero_le _
  | n + 1 => by
    show sizeC (mapL (cellF K S i ans) (upto n ++ [n])) ≤ 3 * (n + 1)
    rw [Found.Pnp2694.mapL_app, Found.Pnp2693.size_app]
    have h1 := size_upto K S i ans hz n
    have h2 : sizeC [cellF K S i ans n] ≤ 3 := by
      show gatesV (cellF K S i ans n) + 1 + 0 ≤ 3
      rw [Nat.add_zero]
      exact size_cell K S i ans hz n
    have e : 3 * (n + 1) = 3 * n + 3 := by lib_nat
    rw [e]
    exact Nat.add_le_add h1 h2

theorem size_row0 : forall n, sizeC (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto n)) ≤ 3 * n
  | 0 => Nat.zero_le _
  | n + 1 => by
    show sizeC (mapL (fun j => (FmV.cst (Nat.ble j 0) : V)) (upto n ++ [n])) ≤ 3 * (n + 1)
    rw [Found.Pnp2694.mapL_app, Found.Pnp2693.size_app]
    have e : 3 * (n + 1) = 3 * n + 3 := by lib_nat
    rw [e]
    exact Nat.add_le_add (size_row0 n) (Nat.le_succ_of_le (Nat.le_succ 1))

/-- **The rows cost at most (M + 1) 3 S.** -/
theorem size_rows (K S : Nat) (ans : Nat -> V) (hz : forall i, gatesV (ans i) = 0) :
    forall M, sizeC (rowsF K S ans M) ≤ (M + 1) * (3 * S)
  | 0 => by
    show sizeC (row0 S) ≤ (0 + 1) * (3 * S)
    rw [Nat.zero_add, Nat.one_mul]
    exact size_row0 S
  | M + 1 => by
    show sizeC (rowsF K S ans M ++ rowF K S M ans) ≤ (M + 1 + 1) * (3 * S)
    rw [Found.Pnp2693.size_app]
    have e : (M + 1 + 1) * (3 * S) = (M + 1) * (3 * S) + 3 * S := by
      generalize M + 1 = P
      generalize 3 * S = Q
      lib_nat
    rw [e]
    exact Nat.add_le_add (size_rows K S ans hz M) (size_upto K S M ans hz S)

end Found.Pnp2702

#print axioms Found.Pnp2702.len_mapL_upto
#print axioms Found.Pnp2702.rdW_upto
#print axioms Found.Pnp2702.ble_step
#print axioms Found.Pnp2702.ix_lt
#print axioms Found.Pnp2702.ix_le
#print axioms Found.Pnp2702.rows_val
#print axioms Found.Pnp2702.count_val
#print axioms Found.Pnp2702.size_cell
#print axioms Found.Pnp2702.size_upto
#print axioms Found.Pnp2702.size_row0
#print axioms Found.Pnp2702.size_rows
