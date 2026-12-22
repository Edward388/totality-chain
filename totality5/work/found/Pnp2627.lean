/-
  T330 piece 2627. found/Pnp2627 -- H67 path (i), piece K4b-1c: every gate list is a well-formed circuit plus 3 gates.
  The evaluator of Pnp2623 reads any string as NAND gates whose wire references may point past the wires that exist
  (rdW then gives false). Three constant gates in front (not x_0, true, false at wires N, N+1, N+2) and the renaming
  mp of references (inputs stay, earlier gates shift by 3, anything else goes to the false wire) turn every gate list
  C into a well-formed gate list of length |C| + 3 with the same output (wfc_fix). rd_mp is the one-step agreement and
  ext_map carries it through the gates.
    * mp, mapC, rdW_skip, rdW_out, ble_false, lt_cancel, rd_mp, ext_map, mp_lt, wfc_map, len_mapC, wfc_app, pre3,
      run_pre3, wfc_fix.
  CIC dependence: none.
-/
import found.Pnp2624
namespace Found.Pnp2627
set_option autoImplicit false
open Found.Pnp679 (rdW)
open Found.Pnp2512 (NG runN WFC)
open Found.Owf140 (app_assoc')

/-- References: inputs stay, earlier gates shift by 3, anything else reads the false wire N + 2. -/
def mp (N k r : Nat) : Nat := cond (Nat.ble (r + 1) N) r (cond (Nat.ble (r + 1) (N + k)) (r + 3) (N + 2))

def mapC (N : Nat) : Nat -> List NG -> List NG
  | _, [] => []
  | k, g :: C => (mp N k g.1, mp N k g.2) :: mapC N (k + 1) C

theorem rdW_skip : forall (x m : List Bool) (j : Nat), rdW (x ++ m) (x.length + j) = rdW m j
  | [], m, j => by show rdW m (0 + j) = rdW m j; rw [Nat.zero_add]
  | _ :: x, m, j => by
    show rdW (_ :: (x ++ m)) (x.length + 1 + j) = rdW m j
    rw [Nat.add_right_comm]
    exact rdW_skip x m j

theorem rdW_out : forall (e : List Bool) (j : Nat), e.length ≤ j -> rdW e j = false
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: e, j + 1, h => rdW_out e j (Nat.le_of_succ_le_succ h)

theorem ble_false : forall a b : Nat, Nat.ble a b = false -> b < a
  | 0, 0, h => by cases h
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (ble_false a b h)

theorem lt_cancel : forall (k m n : Nat), k + m < k + n -> m < n
  | 0, m, n, h => by rw [Nat.zero_add, Nat.zero_add] at h; exact h
  | k + 1, m, n, h => by
    rw [Nat.add_right_comm, Nat.add_right_comm k 1 n] at h
    exact lt_cancel k m n (Nat.lt_of_succ_lt_succ h)

/-- **One reference: the renamed read agrees.** -/
theorem rd_mp (x e : List Bool) (a b : Bool) (r : Nat) :
    rdW (x ++ (a :: b :: false :: e)) (mp x.length e.length r) = rdW (x ++ e) r := by
  unfold mp
  cases h1 : Nat.ble (r + 1) x.length with
  | true =>
    have hr : r < x.length := Nat.le_of_ble_eq_true h1
    show rdW (x ++ _) r = rdW (x ++ e) r
    rw [Found.Pnp2624.rdW_app x _ r hr, Found.Pnp2624.rdW_app x _ r hr]
  | false =>
    have hr : x.length ≤ r := Nat.le_of_lt_succ (ble_false _ _ h1)
    obtain ⟨j, hj⟩ := Found.Pnp765.le_ex _ _ hr
    rw [hj, rdW_skip]
    cases h2 : Nat.ble (x.length + j + 1) (x.length + e.length) with
    | true =>
      show rdW (x ++ (a :: b :: false :: e)) (x.length + j + 3) = rdW e j
      rw [Nat.add_assoc, rdW_skip]
      rfl
    | false =>
      show rdW (x ++ (a :: b :: false :: e)) (x.length + 2) = rdW e j
      rw [rdW_skip]
      have hj2 : x.length + e.length < x.length + (j + 1) := ble_false _ _ h2
      exact (rdW_out e j (Nat.le_of_lt_succ (lt_cancel _ _ _ hj2))).symm

/-- **Through the gates: both runs append the same wires.** -/
theorem ext_map (x : List Bool) (a b : Bool) : forall (C : List NG) (e : List Bool),
    Exists fun f : List Bool => f.length = C.length /\ runN (x ++ e) C = x ++ (e ++ f) /\
      runN (x ++ (a :: b :: false :: e)) (mapC x.length e.length C) = x ++ (a :: b :: false :: (e ++ f))
  | [], e => ⟨[], rfl, by rw [Found.Pnp2624.app_nil2]; rfl, by rw [Found.Pnp2624.app_nil2]; rfl⟩
  | g :: C, e => by
    let v := !(rdW (x ++ e) g.1 && rdW (x ++ e) g.2)
    have hv : (!(rdW (x ++ (a :: b :: false :: e)) (mp x.length e.length g.1) &&
        rdW (x ++ (a :: b :: false :: e)) (mp x.length e.length g.2))) = v := by
      rw [rd_mp, rd_mp]
    obtain ⟨f, hl, h1, h2⟩ := ext_map x a b C (e ++ [v])
    refine ⟨[v] ++ f, congrArg (fun q => q + 1) hl, ?_, ?_⟩
    · show runN ((x ++ e) ++ [v]) C = _
      rw [app_assoc', h1, app_assoc']
    · show runN ((x ++ (a :: b :: false :: e)) ++ [_]) (mapC x.length (e.length + 1) C) = _
      rw [hv, app_assoc']
      have el : (e ++ [v]).length = e.length + 1 := by rw [Found.Pnp2621.len_app']; rfl
      rw [<- el]
      show runN (x ++ (a :: b :: false :: (e ++ [v]))) (mapC x.length (e ++ [v]).length C) = _
      rw [h2, app_assoc']

theorem mp_lt (N j r : Nat) : mp N j r < N + (j + 3) := by
  unfold mp
  cases h1 : Nat.ble (r + 1) N with
  | true => exact Nat.lt_of_lt_of_le (Nat.le_of_ble_eq_true h1) (Nat.le_add_right N _)
  | false =>
    cases h2 : Nat.ble (r + 1) (N + j) with
    | true =>
      show r + 3 < N + (j + 3)
      have e : N + (j + 3) = (N + j) + 3 := (Nat.add_assoc N j 3).symm
      rw [e]; exact Nat.add_lt_add_right (Nat.le_of_ble_eq_true h2) 3
    | false =>
      show N + 2 < N + (j + 3)
      exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) (Nat.le_add_left 3 j)) N

theorem wfc_map (N : Nat) : forall (C : List NG) (j : Nat), WFC N (j + 3) (mapC N j C)
  | [], _ => True.intro
  | g :: C, j => by
    refine ⟨⟨mp_lt N j g.1, mp_lt N j g.2⟩, ?_⟩
    have e : j + 3 + 1 = (j + 1) + 3 := Nat.add_right_comm j 3 1
    show WFC N (j + 3 + 1) (mapC N (j + 1) C)
    rw [e]; exact wfc_map N C (j + 1)

theorem len_mapC (N : Nat) : forall (k : Nat) (C : List NG), (mapC N k C).length = C.length
  | _, [] => rfl
  | k, _ :: C => congrArg (fun q => q + 1) (len_mapC N (k + 1) C)

theorem wfc_app (n : Nat) : forall (A B : List NG) (k : Nat), WFC n k A -> WFC n (k + A.length) B -> WFC n k (A ++ B)
  | [], _, _, _, hB => hB
  | _ :: A, B, k, hA, hB => by
    refine ⟨hA.1, wfc_app n A B (k + 1) hA.2 ?_⟩
    have e : k + (A.length + 1) = k + 1 + A.length := (Nat.add_right_comm k 1 A.length).symm
    rw [<- e]; exact hB

def pre3 (N : Nat) : List NG := [(0, 0), (0, N), (N + 1, N + 1)]

theorem run_pre3 (x : List Bool) (h : 1 ≤ x.length) :
    runN x (pre3 x.length) = x ++ [!(rdW x 0), true, false] := by
  have a0 : forall m : List Bool, rdW (x ++ m) 0 = rdW x 0 := fun m => Found.Pnp2624.rdW_app x m 0 h
  have s1 : forall m : List Bool, rdW (x ++ m) x.length = rdW m 0 := fun m => rdW_skip x m 0
  have e1 : (!(rdW x 0 && rdW x 0)) = !(rdW x 0) := by cases rdW x 0 <;> rfl
  have e2 : (!(rdW x 0 && rdW [!(rdW x 0)] 0)) = true := by cases rdW x 0 <;> rfl
  show runN ((x ++ [!(rdW x 0 && rdW x 0)]) ++ [!(rdW (x ++ [!(rdW x 0 && rdW x 0)]) 0 &&
      rdW (x ++ [!(rdW x 0 && rdW x 0)]) x.length)]) [(x.length + 1, x.length + 1)] = _
  rw [e1, a0, s1, e2, app_assoc']
  show (x ++ [!(rdW x 0), true]) ++ [!(rdW (x ++ [!(rdW x 0), true]) (x.length + 1) &&
      rdW (x ++ [!(rdW x 0), true]) (x.length + 1))] = _
  rw [rdW_skip, app_assoc']
  rfl

/-- **Every gate list is a well-formed circuit with 3 more gates and the same output.** -/
theorem wfc_fix (N : Nat) (hN : 1 ≤ N) (C : List NG) (o : Nat) :
    Exists fun C' : List NG => Exists fun o' : Nat => WFC N 0 C' /\ o' < N + C'.length /\ C'.length = C.length + 3 /\
      forall x : List Bool, x.length = N -> rdW (runN x C') o' = rdW (runN x C) o := by
  refine ⟨pre3 N ++ mapC N 0 C, mp N C.length o, ?_, ?_, ?_, ?_⟩
  · apply wfc_app N (pre3 N) (mapC N 0 C) 0
    · exact ⟨⟨hN, hN⟩, ⟨⟨Nat.zero_lt_succ N, Nat.lt_succ_self N⟩, ⟨⟨Nat.lt_succ_self (N + 1), Nat.lt_succ_self (N + 1)⟩, True.intro⟩⟩⟩
    · exact wfc_map N C 0
  · rw [Found.Pnp2621.len_app', len_mapC]
    show mp N C.length o < N + (3 + C.length)
    rw [Nat.add_comm 3]; exact mp_lt N C.length o
  · rw [Found.Pnp2621.len_app', len_mapC]; exact Nat.add_comm 3 C.length
  · intro x hx
    have hx1 : 1 ≤ x.length := by rw [hx]; exact hN
    rw [Found.Pnp2624.runN_app, <- hx, run_pre3 x hx1]
    obtain ⟨f, hl, h1, h2⟩ := ext_map x (!(rdW x 0)) true C []
    have h2' : runN (x ++ [!(rdW x 0), true, false]) (mapC x.length 0 C) = x ++ ((!(rdW x 0)) :: true :: false :: f) := h2
    have h1' : runN x C = x ++ f := by rw [Found.Pnp2624.app_nil2] at h1; exact h1
    rw [h2', h1', <- hl]
    exact rd_mp x f _ true o

end Found.Pnp2627

#print axioms Found.Pnp2627.rdW_skip
#print axioms Found.Pnp2627.rdW_out
#print axioms Found.Pnp2627.ble_false
#print axioms Found.Pnp2627.lt_cancel
#print axioms Found.Pnp2627.rd_mp
#print axioms Found.Pnp2627.ext_map
#print axioms Found.Pnp2627.mp_lt
#print axioms Found.Pnp2627.wfc_map
#print axioms Found.Pnp2627.len_mapC
#print axioms Found.Pnp2627.wfc_app
#print axioms Found.Pnp2627.run_pre3
#print axioms Found.Pnp2627.wfc_fix
