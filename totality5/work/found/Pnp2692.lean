/-
  T330 piece 2692. found/Pnp2692 -- W53s attack (s7b-3d): value matching for mod-3 gates without Yu's condition.
  Pnp2686.val3 needed the forms to be independent and to satisfy Yu's support condition MS. Here the condition is
  reached by clearing coordinates (LibAccYuRed.yu_reduce, window 4): a set T of at most 4|U| coordinates and an
  independent list B with MS that spans the forms with T cleared. Yu's solution x0 for B (LibAccYuSupp.yu_supp,
  at most 2|B| ones, matching the value at the all-ones point) together with 1 on T gives a 0/1 point x with
  every form taking its all-ones value (yu_any): on T the two points agree, off T the cleared form lies in the
  span of B (sp_eq). So for any list of gates that read their form mod 3 and N > 6|gs|, ValSol holds and the
  gate list does not separate AND (val3n, sep3n_fail): this case of W53s is closed with no extra hypothesis.
    * lin_add, lin_smul, lin_zero, lin_congr, lin_congrP, sp_eq, lin_split, mem_nth, cnt_ff, cnt_lt_zero, z3_all,
      yu_any, mem_formsG, val3n, sep3n_fail.
  CIC dependence: none.
-/
import found.Pnp2686
import lib.acc.AccYuRed
namespace Found.Pnp2692
set_option autoImplicit false
open DetChain
open LibMod (md ZN znR)
open LibAccALMSol (linEv)
open LibAccVecSp (InSp)
open LibAccRm (msk cntT)
open LibAccYuSol (nthF)
open Found.Pnp2579 (Gate)
open Found.Pnp2578 (lsum)
open Found.Pnp2678 (Sep)
open Found.Pnp2683 (ValSol)
open Found.Pnp2686 (wF formsG)

theorem lin_add {R : Type} (K : CRing R) (v w : Nat -> R) (p : Nat -> Bool) : forall n,
    linEv K (fun j => K.add (v j) (w j)) p n = K.add (linEv K v p n) (linEv K w p n)
  | 0 => (K.zero_add K.zero).symm
  | n + 1 => by
    show K.add (linEv K (fun j => K.add (v j) (w j)) p n) (cond (p n) (K.add (v n) (w n)) K.zero)
      = K.add (K.add (linEv K v p n) (cond (p n) (v n) K.zero)) (K.add (linEv K w p n) (cond (p n) (w n) K.zero))
    rw [lin_add K v w p n, DetChain.add_mid4 K]
    cases p n with
    | true => rfl
    | false => exact congrArg (K.add _) (K.zero_add K.zero).symm

theorem lin_smul {R : Type} (K : CRing R) (c : R) (v : Nat -> R) (p : Nat -> Bool) : forall n,
    linEv K (fun j => K.mul c (v j)) p n = K.mul c (linEv K v p n)
  | 0 => (DetChain.mul_zero K c).symm
  | n + 1 => by
    show K.add (linEv K (fun j => K.mul c (v j)) p n) (cond (p n) (K.mul c (v n)) K.zero)
      = K.mul c (K.add (linEv K v p n) (cond (p n) (v n) K.zero))
    rw [lin_smul K c v p n, K.distrib]
    cases p n with
    | true => rfl
    | false => exact congrArg (K.add _) (DetChain.mul_zero K c).symm

theorem lin_zero {R : Type} (K : CRing R) (p : Nat -> Bool) : forall n, linEv K (fun _ => K.zero) p n = K.zero
  | 0 => rfl
  | n + 1 => by
    show K.add (linEv K (fun _ => K.zero) p n) (cond (p n) K.zero K.zero) = K.zero
    rw [lin_zero K p n]
    cases p n with
    | true => exact K.zero_add K.zero
    | false => exact K.zero_add K.zero

theorem lin_congr {R : Type} (K : CRing R) (v w : Nat -> R) (p : Nat -> Bool) : forall n,
    (forall j, j < n -> v j = w j) -> linEv K v p n = linEv K w p n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (linEv K v p n) (cond (p n) (v n) K.zero) = K.add (linEv K w p n) (cond (p n) (w n) K.zero)
    rw [lin_congr K v w p n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

theorem lin_congrP {R : Type} (K : CRing R) (v : Nat -> R) (p q : Nat -> Bool) : forall n,
    (forall j, j < n -> p j = q j) -> linEv K v p n = linEv K v q n
  | 0, _ => rfl
  | n + 1, h => by
    show K.add (linEv K v p n) (cond (p n) (v n) K.zero) = K.add (linEv K v q n) (cond (q n) (v n) K.zero)
    rw [lin_congrP K v p q n (fun j hj => h j (Nat.lt_succ_of_lt hj)), h n (Nat.lt_succ_self n)]

/-- Two points that agree on every form of B agree on its span. -/
theorem sp_eq {R : Type} (K : CRing R) (N : Nat) (B : List (Nat -> R)) (x y : Nat -> Bool)
    (hB : forall b, b ∈ B -> linEv K b x N = linEv K b y N) (v : Nat -> R) (h : InSp K N B v) :
    linEv K v x N = linEv K v y N := by
  induction h with
  | zero => exact (lin_zero K x N).trans (lin_zero K y N).symm
  | gen v hv => exact hB v hv
  | add v w _ _ ih1 ih2 => rw [lin_add K v w x N, lin_add K v w y N, ih1, ih2]
  | smul c v _ ih => rw [lin_smul K c v x N, lin_smul K c v y N, ih]
  | congr v w _ hvw ih => exact (lin_congr K v w x N hvw).symm.trans (ih.trans (lin_congr K v w y N hvw))

theorem lin_split {R : Type} (K : CRing R) (Z p : Nat -> Bool) (u : Nat -> R) : forall n,
    linEv K u p n = K.add (linEv K u (fun j => p j && !Z j) n) (linEv K u (fun j => p j && Z j) n)
  | 0 => (K.zero_add K.zero).symm
  | n + 1 => by
    show K.add (linEv K u p n) (cond (p n) (u n) K.zero) = K.add (K.add (linEv K u (fun j => p j && !Z j) n)
      (cond (p n && !Z n) (u n) K.zero)) (K.add (linEv K u (fun j => p j && Z j) n) (cond (p n && Z n) (u n) K.zero))
    rw [lin_split K Z p u n, DetChain.add_mid4 K]
    cases p n with
    | false => cases Z n with
      | false => exact congrArg (K.add _) (K.zero_add K.zero).symm
      | true => exact congrArg (K.add _) (K.zero_add K.zero).symm
    | true => cases Z n with
      | false => exact congrArg (K.add _) (DetChain.add_zero' K (u n)).symm
      | true => exact congrArg (K.add _) (K.zero_add (u n)).symm

theorem mem_nth {R : Type} (K : CRing R) : forall (B : List (Nat -> R)) (b : Nat -> R), b ∈ B ->
    Exists fun j => j < B.length /\ nthF K B j = b
  | _ :: _, _, .head _ => ⟨0, Nat.zero_lt_succ _, rfl⟩
  | _ :: B, b, .tail _ h => match mem_nth K B b h with
    | ⟨j, hj, e⟩ => ⟨j + 1, Nat.succ_lt_succ hj, e⟩

theorem cnt_ff : forall n, cntT (fun _ => false) n = 0
  | 0 => rfl
  | n + 1 => by
    show cntT (fun _ => false) n + 0 = 0
    rw [cnt_ff n]

theorem cnt_lt_zero (x : Nat -> Bool) : forall n, cntT x n < n -> Exists fun k => k < n /\ x k = false
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, h => by
    cases e : x n with
    | false => exact ⟨n, Nat.lt_succ_self n, e⟩
    | true =>
      have h' : cntT x n + cond (x n) 1 0 < n + 1 := h
      rw [e] at h'
      obtain ⟨k, hk, ek⟩ := cnt_lt_zero x n (Nat.lt_of_succ_lt_succ h')
      exact ⟨k, Nat.lt_succ_of_lt hk, ek⟩

theorem z3_all (c : ZN 2) : c ∈ [LibAccTower.z0, LibAccTower.z1, LibAccTower.z2] := by
  cases LibAccTower.zn_cases c with
  | inl h => rw [h]; exact .head _
  | inr h => cases h with
    | inl h => rw [h]; exact .tail _ (.head _)
    | inr h => rw [h]; exact .tail _ (.tail _ (.head _))

/-- **A 0/1 point with a zero where every form takes its all-ones value.** -/
theorem yu_any (N : Nat) (U : List (Nat -> ZN 2)) (hN : 4 * U.length + 2 * U.length < N) :
    Exists fun x : Nat -> Bool => (Exists fun k => k < N /\ x k = false) /\
      forall u, u ∈ U -> linEv (znR 2) u x N = linEv (znR 2) u (fun _ => true) N := by
  obtain ⟨T, B, hT, hBi, hBm, hBs, hUs⟩ := LibAccYuRed.yu_reduce LibAccTower.fld3 LibAccTower.fld3_one
    [LibAccTower.z0, LibAccTower.z1, LibAccTower.z2] z3_all N (fun i => 4 * i - 2) (fun i => Nat.sub_le _ _) U
  have hBl : B.length ≤ U.length := by
    have h := LibAccElim.steinitz LibAccTower.fld3 LibAccTower.fld3_one N (U.map (msk (znR 2) T)) B hBi hBs
    rw [LibAccYuSupp.len_map2] at h
    exact h
  have hx0 : Exists fun x0 : Nat -> Bool => cntT x0 N ≤ 2 * B.length /\
      forall b, b ∈ B -> linEv (znR 2) b x0 N = linEv (znR 2) b (fun _ => true) N := by
    cases B with
    | nil => exact ⟨fun _ => false, Nat.le_of_eq (cnt_ff N), fun _ h => nomatch h⟩
    | cons b0 B' =>
      obtain ⟨x0, hc, hx⟩ := LibAccYuSupp.yu_supp N B'.length (b0 :: B') rfl hBi hBm
        (fun j => linEv (znR 2) (nthF (znR 2) (b0 :: B') j) (fun _ => true) N)
      refine ⟨x0, hc, fun b hb => ?_⟩
      obtain ⟨j, hj, e⟩ := mem_nth (znR 2) _ b hb
      rw [<- e]
      exact hx j hj
  obtain ⟨x0, hc0, hx0⟩ := hx0
  refine ⟨fun j => T j || x0 j, ?_, fun u hu => ?_⟩
  · apply cnt_lt_zero
    exact Nat.lt_of_le_of_lt (Nat.le_trans (LibAccYuRed.cnt_or T x0 N)
      (Nat.add_le_add hT (Nat.le_trans hc0 (Nat.mul_le_mul_left 2 hBl)))) hN
  · have e1 := lin_split (znR 2) T (fun j => T j || x0 j) u N
    have e2 := lin_split (znR 2) T (fun _ => true) u N
    have a1 : linEv (znR 2) u (fun j => (T j || x0 j) && !T j) N = linEv (znR 2) u (fun j => true && !T j) N :=
      (lin_congrP (znR 2) u _ (fun j => x0 j && !T j) N (fun j _ => by cases T j <;> cases x0 j <;> rfl)).trans
        ((LibAccYuSupp.lin_msk T x0 u N).symm.trans
          ((sp_eq (znR 2) N B x0 (fun _ => true) hx0 _ (hUs u hu)).trans (LibAccYuSupp.lin_msk T (fun _ => true) u N)))
    have a2 : linEv (znR 2) u (fun j => (T j || x0 j) && T j) N = linEv (znR 2) u (fun j => true && T j) N :=
      lin_congrP (znR 2) u _ _ N (fun j _ => by cases T j <;> cases x0 j <;> rfl)
    exact e1.trans ((congr (congrArg (znR 2).add a1) a2).trans e2.symm)

theorem mem_formsG : forall (gs : List Gate) (g : Gate), List.Mem g gs -> wF g.1 ∈ formsG gs
  | _ :: _, _, .head _ => .head _
  | _ :: gs, g, .tail _ h => .tail _ (mem_formsG gs g h)

/-- **Value matching for gates that read their form mod 3, with no condition on the forms.** -/
theorem val3n (N : Nat) (gs : List Gate) (hp3 : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hN : 4 * gs.length + 2 * gs.length < N) : ValSol N gs := by
  obtain ⟨x, hz, hx⟩ := yu_any N (formsG gs) (by rw [Found.Pnp2686.len_formsG]; exact hN)
  refine ⟨x, hz, fun g hg => ?_⟩
  have h1 := congrArg Subtype.val (hx (wF g.1) (mem_formsG gs g hg))
  rw [Found.Pnp2686.lin_lsum, Found.Pnp2686.lin_lsum] at h1
  rw [Found.Pnp2661.per_md 3 g.2 (hp3 g hg) (lsum g.1 x N),
    Found.Pnp2661.per_md 3 g.2 (hp3 g hg) (lsum g.1 (fun _ => true) N), h1]

/-- **Gates reading their form mod 3 never separate AND once N > 6 |gs|.** -/
theorem sep3n_fail (N : Nat) (gs : List Gate) (hp3 : forall g, List.Mem g gs -> forall v, g.2 (v + 3) = g.2 v)
    (hN : 4 * gs.length + 2 * gs.length < N) : Not (Sep N gs) :=
  Found.Pnp2683.val_not_sep N gs (val3n N gs hp3 hN)

end Found.Pnp2692

#print axioms Found.Pnp2692.lin_add
#print axioms Found.Pnp2692.lin_smul
#print axioms Found.Pnp2692.lin_zero
#print axioms Found.Pnp2692.lin_congr
#print axioms Found.Pnp2692.lin_congrP
#print axioms Found.Pnp2692.sp_eq
#print axioms Found.Pnp2692.lin_split
#print axioms Found.Pnp2692.mem_nth
#print axioms Found.Pnp2692.cnt_ff
#print axioms Found.Pnp2692.cnt_lt_zero
#print axioms Found.Pnp2692.z3_all
#print axioms Found.Pnp2692.yu_any
#print axioms Found.Pnp2692.mem_formsG
#print axioms Found.Pnp2692.val3n
#print axioms Found.Pnp2692.sep3n_fail
