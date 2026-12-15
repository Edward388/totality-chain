/-
  T330 piece 1506. found/Pnp1506 -- simulating one block with the end pc kept (route (a)-2,
  PNP_MAP note 91 progress 137): SimEAt is SimAt of Pnp1342 with the clock-empty exit of block n at
  Z + 2 n, the exit block jumping to Z + 2 L, and the pc ladder of Pnp1505 at Z, which pushes the
  end pc onto a fresh register v and goes on to E, where u and the clock are cleared as before.
  simE_run: the conclusions of sim_run, and v holds onesL of the clamped end pc
  mnL (irunW m xs P b c).pc L.

  SimEAt; mn_leL, simE_run.
    * SimEAt; simE_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1505
import found.Pnp1342

namespace Found.Pnp1506

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns inthI)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp779 (onesL)
open Found.Pnp1237 (irunW)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (CopyAt copy_run app_nil2)
open Found.Pnp1304 (PlacedAt wBlk adr Ab Be mnL)
open Found.Pnp1305 (Cnt SCorr SOk nb_lt nb_gt t_ab t_be hiR hiT hiA hiB)
open Found.Pnp1504 (srunE)
open Found.Pnp1505 (LadAt lad_run)
open Found.Pnp1327 (DispAt disp_run)
open Found.Pnp1326 (len_ones1)

structure SimEAt (q : List IIns) (o S t u v T w Z E e : Nat) (P : List IIns) : Prop where
  cp : CopyAt q o S T t (o + 12)
  dp : DispAt q (o + 12) u w P.length
  bl : forall n ins, inthI P n = some ins -> PlacedAt q (w + 8 * n) (wBlk T T (Z + 2 * n) w P.length n ins)
  ex : inthI q (w + 8 * P.length) = some (.base (.jmp (Z + 2 * P.length)))
  ld : LadAt q Z v E P.length
  cu : Found.Pnp861.ClrAt q E u (E + 1)
  ct : Found.Pnp861.ClrAt q (E + 1) T e

theorem mn_leL : forall a L : Nat, mnL a L <= L
  | 0, _ => Nat.zero_le _
  | _ + 1, 0 => Nat.le_refl 0
  | a + 1, L + 1 => Nat.succ_le_succ (mn_leL a L)

/-- Simulating one block, with the end pc left in v. -/
theorem simE_run (xs : List (List Bool)) (q : List IIns) (o S t u v T w Z E e : Nat) (P : List IIns)
    (he : SimEAt q o S t u v T w Z E e P) (hok : forall n ins, inthI P n = some ins -> SOk T ins)
    (hS : 3 * T + 1 <= S) (ht : 3 * T + 1 <= t) (hu : 3 * T + 1 <= u)
    (hSt : Nat.beq S t = false) (hSu : Nat.beq S u = false) (htu : Nat.beq t u = false)
    (hv : 3 * T + 1 <= v) (hSv : Nat.beq S v = false) (htv : Nat.beq t v = false) (huv : Nat.beq u v = false)
    (m b : Nat) (c : Cfg) (x : Nat -> List Bool)
    (hlo : forall r, r < T -> x r = c.regs r)
    (hcnt : forall r, r < T -> Cnt m (c.regs r) (x (Ab T r)) (x (Be T r)))
    (hT : x T = []) (hxS : x S = onesL b) (hxt : x t = []) (hxu : x u = onesL c.pc) (hxv : x v = []) :
    Exists fun N => Exists fun y =>
      N <= (7 * b + 2) + (c.pc + 1) + (5 * b + 1) + (2 * mnL (irunW m xs P b c).pc P.length + 1) + (c.pc + 1) + (b + 1) /\ IRuns xs q N o x e y /\
      (forall r, r < T -> y r = (irunW m xs P b c).regs r) /\
      (forall r, r < T -> Cnt m ((irunW m xs P b c).regs r) (y (Ab T r)) (y (Be T r))) /\
      y T = [] /\ y u = [] /\ y v = onesL (mnL (irunW m xs P b c).pc P.length) /\
      (forall i, 3 * T + 1 <= i -> Nat.beq i u = false -> Nat.beq i v = false -> y i = x i) := by
  have TS : Nat.beq T S = false := hcd' _ _ (hiT T S hS)
  have Tt : Nat.beq T t = false := hcd' _ _ (hiT T t ht)
  have Tu : Nat.beq T u = false := hcd' _ _ (hiT T u hu)
  -- fill the clock
  obtain ⟨N1, y1, b1, R1, a1, c1, t1, k1⟩ := copy_run xs q o S T t (o + 12) he.cp hSt Tt (hcd' _ _ TS) TS
    (hcd' _ _ hSt) (onesL b) [] x hxS hT hxt
  rw [len_ones1] at b1
  rw [app_nil2] at c1
  have lo1 : forall a, a < 3 * T + 1 -> Nat.beq a T = false -> y1 a = x a := fun a h hT' =>
    k1 a (hcd' _ _ (nb_gt S a (Nat.lt_of_lt_of_le h hS))) hT' (hcd' _ _ (nb_gt t a (Nat.lt_of_lt_of_le h ht)))
  have y1u : y1 u = onesL c.pc := by rw [k1 u (hcd' _ _ hSu) (hcd' _ _ Tu) (hcd' _ _ htu)]; exact hxu
  -- dispatch to the block of the stored pc
  obtain ⟨N2, y2, b2, R2, k2, l2⟩ := disp_run xs q (o + 12) u w P.length he.dp c.pc y1 y1u
  have lo2 : forall a, a < 3 * T + 1 -> y2 a = y1 a := fun a h =>
    k2 a (hcd' _ _ (nb_gt u a (Nat.lt_of_lt_of_le h hu)))
  have rT : forall r, r < T -> r < 3 * T + 1 := fun r hr => Nat.lt_of_lt_of_le hr
    (Nat.le_trans (Nat.le_add_right T (T + T)) (Nat.le_trans (Nat.le_of_eq (by lib_nat)) (Nat.le_succ _)))
  have aT : forall r, r < T -> Ab T r < 3 * T + 1 := fun r hr => by
    show r + (T + 1) < 3 * T + 1
    have e : 3 * T + 1 = T + (T + 1) + T := by lib_nat
    rw [e]; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right hr _) (Nat.le_add_right _ _)
  have bT : forall r, r < T -> Be T r < 3 * T + 1 := fun r hr => by
    show r + (T + T + 1) < 3 * T + 1
    have e : 3 * T + 1 = T + (T + T + 1) := by lib_nat
    rw [e]; exact Nat.add_lt_add_right hr _
  have sc : SCorr T m w P.length c (Cfg.mk (adr w P.length c.pc) y2) :=
    ⟨rfl, fun r hr => by
        show y2 r = _; rw [lo2 r (rT r hr), lo1 r (rT r hr) (nb_lt r T hr)]; exact hlo r hr,
      fun r hr => by
        show Cnt m (c.regs r) (y2 (Ab T r)) (y2 (Be T r))
        rw [lo2 _ (aT r hr), lo2 _ (bT r hr), lo1 _ (aT r hr) (nb_gt _ T (t_ab T r)), lo1 _ (bT r hr) (nb_gt _ T (t_be T r))]
        exact hcnt r hr⟩
  have y2T : y2 T = onesL b := by
    rw [lo2 T (Nat.lt_of_lt_of_le (Nat.lt_succ_self T) (Nat.succ_le_succ (Nat.le_trans (Nat.le_add_right T (T + T))
      (Nat.le_of_eq (by lib_nat)))))]; exact c1
  -- run the block
  obtain ⟨N3, y3, b3, R3, y3lo, y3c, y3T, y3f⟩ := srunE xs q T m w (fun n => Z + 2 * n) P he.bl hok he.ex b c
    (Cfg.mk (adr w P.length c.pc) y2) sc y2T
  -- the ladder puts the end pc into v
  have Tv : Nat.beq T v = false := hcd' _ _ (hiT T v hv)
  obtain ⟨y3', R3', y3v, k3'⟩ := lad_run xs q Z v E P.length he.ld (mnL (irunW m xs P b c).pc P.length)
    (mn_leL _ _) y3
  -- clear the pc register and the clock
  obtain ⟨y4, R4, y4u, k4⟩ := Found.Pnp861.clr_run xs q E u (E + 1) he.cu _ y3' rfl
  obtain ⟨y5, R5, y5T, k5⟩ := Found.Pnp861.clr_run xs q (E + 1) T e he.ct _ y4 rfl
  have k45 : forall i, Nat.beq i T = false -> Nat.beq i u = false -> Nat.beq i v = false -> y5 i = y3 i :=
    fun i h1 h2 h3 => by rw [k5 i h1, k4 i h2]; exact k3' i h3
  have y3u : (y3' u).length <= c.pc := by rw [k3' u huv, y3f u hu]; exact l2
  have y4T : (y4 T).length <= b := by rw [k4 T Tu, k3' T Tv]; exact y3T
  refine ⟨N1 + N2 + N3 + (2 * mnL (irunW m xs P b c).pc P.length + 1) + ((y3' u).length + 1) + ((y4 T).length + 1),
    y5, ?_, ?_, ?_, ?_, y5T, ?_, ?_, ?_⟩
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add b1 b2) b3) (Nat.le_refl _))
      (Nat.add_le_add_right y3u 1)) (Nat.add_le_add_right y4T 1)
  · exact iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _ (iruns_seq xs q _ _ _ _ _ _ _ _
      (iruns_seq xs q _ N3 _ _ _ _ _ _ (iruns_seq xs q N1 N2 _ _ _ _ _ _ R1 R2) R3) R3') R4) R5
  · intro r hr
    rw [k45 r (nb_lt r T hr) (nb_lt r u (Nat.lt_of_lt_of_le (rT r hr) hu)) (nb_lt r v (Nat.lt_of_lt_of_le (rT r hr) hv))]
    exact y3lo r hr
  · intro r hr
    rw [k45 _ (nb_gt _ T (t_ab T r)) (nb_lt _ u (Nat.lt_of_lt_of_le (aT r hr) hu)) (nb_lt _ v (Nat.lt_of_lt_of_le (aT r hr) hv)),
      k45 _ (nb_gt _ T (t_be T r)) (nb_lt _ u (Nat.lt_of_lt_of_le (bT r hr) hu)) (nb_lt _ v (Nat.lt_of_lt_of_le (bT r hr) hv))]
    exact y3c r hr
  · rw [k5 u (hcd' _ _ Tu)]; exact y4u
  · rw [k5 v (hcd' _ _ Tv), k4 v (hcd' _ _ huv), y3v, y3f v hv]
    show onesL _ ++ y2 v = _
    rw [k2 v (hcd' _ _ huv), k1 v (hcd' _ _ hSv) (hcd' _ _ Tv) (hcd' _ _ htv), hxv]
    exact Found.Pnp1294.app_nil2 _
  · intro i hi hiu hiv
    have iT : Nat.beq i T = false := hiT T i hi
    rw [k45 i iT hiu hiv, y3f i hi]
    show y2 i = x i
    rw [k2 i hiu]
    cases eS : Nat.beq i S with
    | true => rw [Found.Pnp1279.eq_of_beq i S eS]; rw [a1, hxS]
    | false =>
      cases et : Nat.beq i t with
      | true => rw [Found.Pnp1279.eq_of_beq i t et]; rw [t1, hxt]
      | false => exact k1 i eS iT et

end Found.Pnp1506

#print axioms Found.Pnp1506.mn_leL
#print axioms Found.Pnp1506.simE_run
