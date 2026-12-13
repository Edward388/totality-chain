/-
  T330 piece 1343. found/Pnp1343 -- reading a list through a pointer (route (a)-2, step (viii),
  PNP_MAP note 91 progress 47, part (i)): a record holds, in place of an inline source list, a binary
  field from which the pointer is built. PtrAt q o k S G P D e ps copies the field register P onto the
  position register G + 3 of a second reader group (CopyAt, Pnp1294), pushes the constant bits ps on
  it (PushesAt, pushes_run: the register becomes rA ps p, of value val ps + 2^|ps| binV p by binV_rA;
  with ps the slot bits of a register this makes the pointer from a node number), reads W bits from
  there onto D with the width taken from the supply S (Pnp1337) and clears G + 3 and P (Pnp861).
  ptr_run: it ends at e within 7 |p| + 2 + |ps| + (21 W + 3 + 6 (|p| + |ps|)) + (|p| + |ps| + W + 1) +
  (|p| + 1) steps, D holds the W bits at position binV (rA ps p), P, G + 1 .. G + 4 are empty and S is
  kept, and every other register is as before. ones_le_len bounds the ones of a list by its length).

  PushesAt, PtrAt; pushes_run, binV_rA, len_rA', ones_le_len, ptr_run.
    * PushesAt, PtrAt; pushes_run, binV_rA, ptr_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1337
import found.Pnp686

namespace Found.Pnp1343

open Found.Pnp774 (IIns binV inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp819 (ones)
open Found.Pnp1289 (rdL hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2 rA)
open Found.Pnp1337 (FldAtS fldS_run)

/-- The constant pushes of the bits bs onto register P, one instruction each. -/
def PushesAt (q : List IIns) (o P : Nat) : List Bool -> Prop
  | [] => True
  | b :: bs => inthI q o = some (.base (.push P b)) /\ PushesAt q (o + 1) P bs

structure PtrAt (q : List IIns) (o k S G P D e : Nat) (ps : List Bool) : Prop where
  cp : CopyAt q o P (G + 3) (G + 2) (o + 12)
  pu : PushesAt q (o + 12) (G + 3) ps
  rd : FldAtS q (o + 12 + ps.length) k S G D
  c3 : Found.Pnp861.ClrAt q (o + 37 + ps.length) (G + 3) (o + 38 + ps.length)
  cP : Found.Pnp861.ClrAt q (o + 38 + ps.length) P e

theorem pushes_run (xs : List (List Bool)) (q : List IIns) (P : Nat) :
    forall (ps : List Bool) (o : Nat) (x : Nat -> List Bool), PushesAt q o P ps ->
      Exists fun y => IRuns xs q ps.length o x (o + ps.length) y /\ y P = rA ps (x P) /\
        forall i, Nat.beq i P = false -> y i = x i
  | [], o, x, _ => ⟨x, ⟨rfl, fun _ => rfl⟩, rfl, fun _ _ => rfl⟩
  | b :: ps, o, x, h => by
    have s1 := Found.Pnp801.irun1_push xs q o P b h.1 x
    obtain ⟨y, R, yP, yk⟩ := pushes_run xs q P ps (o + 1) (Found.Pnp20.upd x P (b :: x P)) h.2
    have e1 : o + 1 + ps.length = o + (ps.length + 1) := Found.Pnp1289.e_pos o ps.length
    rw [e1] at R
    refine ⟨y, ?_, ?_, fun i hi => by rw [yk i hi]; exact Found.Pnp20.upd_other x P i _ hi⟩
    · have t := iruns_seq xs q 1 ps.length _ _ _ _ _ _ s1 R
      rw [Nat.add_comm 1 ps.length] at t; exact t
    · rw [yP, Found.Pnp20.upd_same]; rfl

/-- The value of a reversed push: binV (rA u acc) = val u + 2^|u| binV acc (val most significant first). -/
theorem binV_rA : forall (u acc : List Bool),
    binV (rA u acc) = Found.Pnp676.val u + Found.Pnp676.p2 u.length * binV acc
  | [], acc => by show binV acc = 0 + 1 * binV acc; lib_nat
  | false :: u, acc => by
    show binV (rA u (false :: acc)) = Found.Pnp676.val u + (Found.Pnp676.p2 u.length + Found.Pnp676.p2 u.length) * binV acc
    rw [binV_rA u (false :: acc)]
    show Found.Pnp676.val u + Found.Pnp676.p2 u.length * (2 * binV acc) = _
    lib_nat
  | true :: u, acc => by
    show binV (rA u (true :: acc)) =
      Found.Pnp676.p2 u.length + Found.Pnp676.val u + (Found.Pnp676.p2 u.length + Found.Pnp676.p2 u.length) * binV acc
    rw [binV_rA u (true :: acc)]
    show Found.Pnp676.val u + Found.Pnp676.p2 u.length * (2 * binV acc + 1) = _
    lib_nat

theorem len_rA' : forall (u acc : List Bool), (rA u acc).length = u.length + acc.length
  | [], acc => (Nat.zero_add _).symm
  | _ :: u, acc => by
    show (rA u _).length = _
    rw [len_rA' u]; show u.length + (acc.length + 1) = u.length + 1 + acc.length; lib_nat

theorem ones_le_len : forall l : List Bool, ones l <= l.length
  | [] => Nat.le_refl 0
  | false :: l => Nat.le_trans (ones_le_len l) (Nat.le_succ _)
  | true :: l => Nat.succ_le_succ (ones_le_len l)

/-- Reading W bits at the position held in a pointer register. -/
theorem ptr_run (xs : List (List Bool)) (q : List IIns) (o k S G P D e : Nat) (ps : List Bool) (he : PtrAt q o k S G P D e ps)
    (hD : forall j, 1 <= j -> j <= 4 -> Nat.beq D (G + j) = false) (hSD : Nat.beq S D = false)
    (hS : forall j, 1 <= j -> j <= 4 -> Nat.beq S (G + j) = false)
    (hP : forall j, 1 <= j -> j <= 4 -> Nat.beq P (G + j) = false) (hPD : Nat.beq P D = false) (hPS : Nat.beq P S = false)
    (W : Nat) (p acc : List Bool) (x : Nat -> List Bool)
    (h0 : x S = onesL W) (h1 : x (G + 1) = []) (h2 : x (G + 2) = []) (h3 : x (G + 3) = [])
    (h4 : x (G + 4) = []) (hp : x P = p) (hd : x D = acc) :
    Exists fun N => Exists fun y => N <= 7 * p.length + 2 + ps.length + (21 * W + 3 + 6 * (p.length + ps.length)) +
        (p.length + ps.length + W + 1) + (p.length + 1) /\
      IRuns xs q N o x e y /\ y S = onesL W /\ y (G + 1) = [] /\ y (G + 2) = [] /\ y (G + 3) = [] /\
      y (G + 4) = [] /\ y P = [] /\ y D = rdL xs k (binV (rA ps p)) W acc /\
      (forall i, (forall j, 1 <= j -> j <= 4 -> Nat.beq i (G + j) = false) -> Nat.beq i D = false ->
        Nat.beq i S = false -> Nat.beq i P = false -> y i = x i) := by
  have l1 : 1 <= 1 := Nat.le_refl 1
  have l2 : 1 <= 2 := Nat.le_of_ble_eq_true rfl
  have l3 : 1 <= 3 := Nat.le_of_ble_eq_true rfl
  have l4 : 1 <= 4 := Nat.le_of_ble_eq_true rfl
  have g23 : Nat.beq (G + 3) (G + 2) = false := Found.Pnp1305.nb_gt _ _ (Nat.lt_succ_self _)
  -- copy the pointer onto the position register
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o P (G + 3) (G + 2) (o + 12) he.cp (hP 2 l2 (Nat.le_of_ble_eq_true rfl))
    g23 (hP 3 l3 (Nat.le_of_ble_eq_true rfl)) (hcd' _ _ (hP 3 l3 (Nat.le_of_ble_eq_true rfl))) (hcd' _ _ (hP 2 l2 (Nat.le_of_ble_eq_true rfl)))
    p [] x hp h3 h2
  rw [app_nil2] at c1
  have k1g : forall c, c = 1 \/ c = 4 -> y1 (G + c) = x (G + c) := fun c hc => by
    cases hc with
    | inl e1 =>
      rw [e1]; exact k1 _ (hcd' _ _ (hP 1 l1 (Nat.le_of_ble_eq_true rfl)))
        (Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G))
        (Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G))
    | inr e4 =>
      rw [e4]; exact k1 _ (hcd' _ _ (hP 4 l4 (Nat.le_refl 4)))
        (Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G))
        (Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G))
  have y1S : y1 S = onesL W := by
    rw [k1 S (hcd' _ _ hPS) (hS 3 l3 (Nat.le_of_ble_eq_true rfl)) (hS 2 l2 (Nat.le_of_ble_eq_true rfl))]; exact h0
  have y1D : y1 D = acc := by
    rw [k1 D (hcd' _ _ hPD) (hD 3 l3 (Nat.le_of_ble_eq_true rfl)) (hD 2 l2 (Nat.le_of_ble_eq_true rfl))]; exact hd
  -- push the slot bits
  obtain ⟨yP, RP, yPp, yPk⟩ := pushes_run xs q (G + 3) ps (o + 12) y1 he.pu
  rw [c1] at yPp
  have kP : forall i, Nat.beq i (G + 3) = false -> yP i = y1 i := yPk
  have g31 : Nat.beq (G + 1) (G + 3) = false := Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G)
  have g32 : Nat.beq (G + 2) (G + 3) = false := Found.Pnp1305.nb_lt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G)
  have g34 : Nat.beq (G + 4) (G + 3) = false := Found.Pnp1305.nb_gt _ _ (Nat.add_lt_add_left (Nat.le_of_ble_eq_true rfl) G)
  -- read W bits from there
  obtain ⟨N2, y2, b2, R2, s2, z1, z2, z3, z4, zd, zk, zl⟩ := fldS_run xs q (o + 12 + ps.length) k S G D he.rd hD hSD hS W
    (rA ps p) acc yP
    (by rw [kP S (hS 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact y1S)
    (by rw [kP _ g31]; exact (k1g 1 (Or.inl rfl)).trans h1) (by rw [kP _ g32]; exact t1) yPp
    (by rw [kP _ g34]; exact (k1g 4 (Or.inr rfl)).trans h4) (by rw [kP D (hD 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact y1D)
  have y2P : y2 P = p := by
    rw [zk P (fun j h1' h2' => hP j h1' h2') (hPD) (hPS), kP P (hP 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact a1
  -- clear the position register and the pointer
  obtain ⟨y3, R3, y3a, y3k⟩ := Found.Pnp861.clr_run xs q (o + 37 + ps.length) (G + 3) (o + 38 + ps.length) he.c3 _ y2 rfl
  have y3P : y3 P = p := by rw [y3k P (hP 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact y2P
  obtain ⟨y4, R4, y4a, y4k⟩ := Found.Pnp861.clr_run xs q (o + 38 + ps.length) P e he.cP _ y3 y3P
  have K : forall i, Nat.beq i P = false -> Nat.beq i (G + 3) = false -> y4 i = y2 i := fun i a b => by
    rw [y4k i a]; exact y3k i b
  have lrp : (rA ps p).length = p.length + ps.length := by rw [len_rA']; exact Nat.add_comm _ _
  have bnd2 : N2 <= 21 * W + 3 + 6 * (p.length + ps.length) :=
    Nat.le_trans (Nat.le_add_right N2 _) (Nat.le_trans b2 (Nat.add_le_add_left (Nat.mul_le_mul_left 6
      (Nat.le_trans (ones_le_len _) (Nat.le_of_eq lrp))) _))
  have bnd3 : (y2 (G + 3)).length + 1 <= p.length + ps.length + W + 1 := by
    rw [<- lrp]; exact Nat.add_le_add_right zl 1
  have e25 : o + 12 + ps.length + 25 = o + 37 + ps.length := by lib_nat
  rw [e25] at R2
  refine ⟨N1 + ps.length + N2 + ((y2 (G + 3)).length + 1) + (p.length + 1), y4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, y4a, ?_, ?_⟩
  · have b1' : N1 <= 7 * p.length + 2 := b1
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1' (Nat.le_refl _)) bnd2) bnd3) (Nat.le_refl _)
  · exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ N2 _ _ _ _ _ _
      (iruns_seq xs q N1 ps.length _ _ _ _ _ _ R1 RP) R2) R3) R4
  · rw [K S (hcd' _ _ hPS) (hS 3 l3 (Nat.le_of_ble_eq_true rfl))]; exact s2
  · rw [K (G + 1) (hcd' _ _ (hP 1 l1 (Nat.le_of_ble_eq_true rfl))) g31]
    exact z1
  · rw [K (G + 2) (hcd' _ _ (hP 2 l2 (Nat.le_of_ble_eq_true rfl))) g32]
    exact z2
  · rw [y4k _ (hcd' _ _ (hP 3 l3 (Nat.le_of_ble_eq_true rfl)))]; exact y3a
  · rw [K (G + 4) (hcd' _ _ (hP 4 l4 (Nat.le_refl 4))) g34]
    exact z4
  · rw [K D (hcd' _ _ hPD) (hD 3 l3 (Nat.le_of_ble_eq_true rfl)), zd]
  · intro i hi hiD hiS hiP
    rw [K i hiP (hi 3 l3 (Nat.le_of_ble_eq_true rfl)), zk i hi hiD hiS, kP i (hi 3 l3 (Nat.le_of_ble_eq_true rfl)),
      k1 i hiP (hi 3 l3 (Nat.le_of_ble_eq_true rfl)) (hi 2 l2 (Nat.le_of_ble_eq_true rfl))]

end Found.Pnp1343

#print axioms Found.Pnp1343.pushes_run
#print axioms Found.Pnp1343.binV_rA
#print axioms Found.Pnp1343.len_rA'
#print axioms Found.Pnp1343.ones_le_len
#print axioms Found.Pnp1343.ptr_run
