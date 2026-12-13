/-
  T330 piece 1323. found/Pnp1323 -- binary to unary (route (a)-2, step (viii), PNP_MAP note 91
  progress 44, part (c5): the skip counts of a window load come from binary fields, and the counted
  gadgets (Pnp1318) take unary counters. The gadget BUAt q o s t u v e is nineteen instructions: it
  reverses s onto t (most significant bit first, RevAt part), then for each bit doubles the unary
  register u through v and adds the bit (msbV). The loops: dbl_run (u to v doubled, 4 k + 1 steps),
  back_run (v back onto u, 3 m + 1 steps). bu_tail: from the reversed bits it ends at e with
  u = onesL (msbV t k), and the steps plus 10 k are at most 10 msbV t k + 5 |t| + 1, so the cost is
  linear in the value, not in 2^width. msbV_rA: msbV (rA l []) 0 = binV l. bu_run puts it together:
  from s = l, t, u, v empty it ends at e with u = onesL (binV l) within 10 binV l + 8 |l| + 2 steps).

  msbV, BUAt, Dist4; e_msb, msbV_gen, msbV_rA, dbl_run, back_run, e_bit, bu_tail, rev_run, bu_run.
    * msbV, BUAt; msbV_rA, bu_run.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1322
import found.Pnp1316

namespace Found.Pnp1323

open Found.Pnp20 (Cfg upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push irun1_jmp irun1_pop_nil irun1_pop_cons)
open Found.Pnp779 (onesL)
open Found.Pnp1289 (hcd')
open Found.Pnp1294 (rA len_rA)
open Found.Pnp1315 (bv)
open Found.Pnp1179 (pw)

/-- The value of a bit list read most significant bit first, after acc. -/
def msbV : List Bool -> Nat -> Nat
  | [], acc => acc
  | c :: l, acc => msbV l (2 * acc + bv c)

theorem e_msb (acc P V c : Nat) : 2 * (acc * P + V) + c = acc * (2 * P) + (2 * V + c) := by lib_nat

theorem msbV_gen : forall (l m : List Bool) (acc : Nat), msbV (rA l m) acc = msbV m (acc * pw 2 l.length + binV l)
  | [], m, acc => by
    show msbV m acc = msbV m (acc * 1 + 0)
    rw [Nat.mul_one]; rfl
  | false :: l, m, acc => by
    show msbV (rA l (false :: m)) acc = _
    rw [msbV_gen l (false :: m) acc]
    show msbV m (2 * (acc * pw 2 l.length + binV l) + 0) = msbV m (acc * (2 * pw 2 l.length) + (2 * binV l + 0))
    rw [e_msb]
  | true :: l, m, acc => by
    show msbV (rA l (true :: m)) acc = _
    rw [msbV_gen l (true :: m) acc]
    show msbV m (2 * (acc * pw 2 l.length + binV l) + 1) = msbV m (acc * (2 * pw 2 l.length) + (2 * binV l + 1))
    rw [e_msb]

theorem msbV_rA (l : List Bool) : msbV (rA l []) 0 = binV l := by
  rw [msbV_gen]; show 0 * pw 2 l.length + binV l = binV l; rw [Nat.zero_mul, Nat.zero_add]

structure Dist4 (s t u v : Nat) : Prop where
  st : Nat.beq s t = false
  su : Nat.beq s u = false
  sv : Nat.beq s v = false
  tu : Nat.beq t u = false
  tv : Nat.beq t v = false
  uv : Nat.beq u v = false

structure BUAt (q : List IIns) (o s t u v e : Nat) : Prop where
  i0 : inthI q o = some (.base (.pop s (o + 5) (o + 1) (o + 3)))
  i1 : inthI q (o + 1) = some (.base (.push t false))
  i2 : inthI q (o + 2) = some (.base (.jmp o))
  i3 : inthI q (o + 3) = some (.base (.push t true))
  i4 : inthI q (o + 4) = some (.base (.jmp o))
  i5 : inthI q (o + 5) = some (.base (.pop t e (o + 6) (o + 13)))
  i6 : inthI q (o + 6) = some (.base (.pop u (o + 10) (o + 7) (o + 7)))
  i7 : inthI q (o + 7) = some (.base (.push v true))
  i8 : inthI q (o + 8) = some (.base (.push v true))
  i9 : inthI q (o + 9) = some (.base (.jmp (o + 6)))
  i10 : inthI q (o + 10) = some (.base (.pop v (o + 5) (o + 11) (o + 11)))
  i11 : inthI q (o + 11) = some (.base (.push u true))
  i12 : inthI q (o + 12) = some (.base (.jmp (o + 10)))
  i13 : inthI q (o + 13) = some (.base (.pop u (o + 17) (o + 14) (o + 14)))
  i14 : inthI q (o + 14) = some (.base (.push v true))
  i15 : inthI q (o + 15) = some (.base (.push v true))
  i16 : inthI q (o + 16) = some (.base (.jmp (o + 13)))
  i17 : inthI q (o + 17) = some (.base (.push u true))
  i18 : inthI q (o + 18) = some (.base (.jmp (o + 10)))

/-- The doubling loop at d (pop u to x, push v twice, jump d), x the exit. -/
theorem dbl_run (xs : List (List Bool)) (q : List IIns) (d x u v : Nat) (huv : Nat.beq u v = false)
    (i0 : inthI q d = some (.base (.pop u x (d + 1) (d + 1)))) (i1 : inthI q (d + 1) = some (.base (.push v true)))
    (i2 : inthI q (d + 2) = some (.base (.push v true))) (i3 : inthI q (d + 3) = some (.base (.jmp d))) :
    forall (k j : Nat) (y : Nat -> List Bool), y u = onesL k -> y v = onesL j ->
      Exists fun z => IRuns xs q (4 * k + 1) d y x z /\ z u = [] /\ z v = onesL (j + k + k) /\
        forall i, Nat.beq i u = false -> Nat.beq i v = false -> z i = y i
  | 0, j, y, hu, hv => ⟨y, irun1_pop_nil xs q d u x _ _ i0 y hu, hu, hv, fun _ _ _ => rfl⟩
  | k + 1, j, y, hu, hv => by
    have hvu : Nat.beq v u = false := hcd' v u huv
    have s1 := irun1_pop_cons xs q d u x (d + 1) (d + 1) i0 y true (onesL k) hu
    let y1 := upd y u (onesL k)
    have v1 : y1 v = onesL j := by show upd y u _ v = _; rw [upd_other y u v _ hvu]; exact hv
    have s2 := irun1_push xs q (d + 1) v true i1 y1
    rw [v1] at s2
    let y2 := upd y1 v (onesL (j + 1))
    have s3 := irun1_push xs q (d + 2) v true i2 y2
    have v2 : y2 v = onesL (j + 1) := upd_same y1 v _
    rw [v2] at s3
    let y3 := upd y2 v (onesL (j + 1 + 1))
    have s4 := irun1_jmp xs q (d + 3) d i3 y3
    have u3 : y3 u = onesL k := by
      show upd y2 v _ u = _; rw [upd_other y2 v u _ huv]
      show upd y1 v _ u = _; rw [upd_other y1 v u _ huv]; exact upd_same y u _
    obtain ⟨z, R, zu, zv, zk⟩ := dbl_run xs q d x u v huv i0 i1 i2 i3 k (j + 1 + 1) y3 u3 (upd_same y2 v _)
    refine ⟨z, ?_, zu, ?_, ?_⟩
    · have e : 4 * (k + 1) + 1 = 1 + (1 + (1 + (1 + (4 * k + 1)))) := by lib_nat
      rw [e]
      exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 _ _ _ _ _ _ _ s3
        (iruns_seq xs q 1 _ _ _ _ _ _ _ s4 R)))
    · rw [zv]; exact congrArg onesL (by lib_nat)
    · intro i h1 h2; rw [zk i h1 h2]
      show upd y2 v _ i = y i; rw [upd_other y2 v i _ h2]
      show upd y1 v _ i = y i; rw [upd_other y1 v i _ h2]; exact upd_other y u i _ h1

/-- The back loop at d (pop v to x, push u, jump d). -/
theorem back_run (xs : List (List Bool)) (q : List IIns) (d x u v : Nat) (huv : Nat.beq u v = false)
    (i0 : inthI q d = some (.base (.pop v x (d + 1) (d + 1)))) (i1 : inthI q (d + 1) = some (.base (.push u true)))
    (i2 : inthI q (d + 2) = some (.base (.jmp d))) :
    forall (m j : Nat) (y : Nat -> List Bool), y v = onesL m -> y u = onesL j ->
      Exists fun z => IRuns xs q (3 * m + 1) d y x z /\ z v = [] /\ z u = onesL (j + m) /\
        forall i, Nat.beq i u = false -> Nat.beq i v = false -> z i = y i
  | 0, j, y, hv, hu => ⟨y, irun1_pop_nil xs q d v x _ _ i0 y hv, hv, hu, fun _ _ _ => rfl⟩
  | m + 1, j, y, hv, hu => by
    have hvu : Nat.beq v u = false := hcd' v u huv
    have s1 := irun1_pop_cons xs q d v x (d + 1) (d + 1) i0 y true (onesL m) hv
    let y1 := upd y v (onesL m)
    have u1 : y1 u = onesL j := by show upd y v _ u = _; rw [upd_other y v u _ huv]; exact hu
    have s2 := irun1_push xs q (d + 1) u true i1 y1
    rw [u1] at s2
    let y2 := upd y1 u (onesL (j + 1))
    have s3 := irun1_jmp xs q (d + 2) d i2 y2
    have v2 : y2 v = onesL m := by show upd y1 u _ v = _; rw [upd_other y1 u v _ hvu]; exact upd_same y v _
    obtain ⟨z, R, zv, zu, zk⟩ := back_run xs q d x u v huv i0 i1 i2 m (j + 1) y2 v2 (upd_same y1 u _)
    refine ⟨z, ?_, zv, ?_, ?_⟩
    · have e : 3 * (m + 1) + 1 = 1 + (1 + (1 + (3 * m + 1))) := by lib_nat
      rw [e]
      exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 _ _ _ _ _ _ _ s2 (iruns_seq xs q 1 _ _ _ _ _ _ _ s3 R))
    · rw [zu]; exact congrArg onesL (by lib_nat)
    · intro i h1 h2; rw [zk i h1 h2]
      show upd y1 u _ i = y i; rw [upd_other y1 u i _ h1]; exact upd_other y v i _ h2

theorem e_bit (k c N F L : Nat) (h : N + 10 * (2 * k + c) <= 10 * F + 5 * L + 1) :
    1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k + c)) + 1 + N))) + 10 * k <= 10 * F + 5 * (L + 1) + 1 := by
  have e1 : 1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k + c)) + 1 + N))) + 10 * k + 7 * c
      = N + 10 * (2 * k + c) + 5 := by lib_nat
  have e2 : 10 * F + 5 * (L + 1) + 1 = 10 * F + 5 * L + 1 + 5 := by lib_nat
  rw [e2]
  exact Nat.le_trans (Nat.le_add_right _ (7 * c)) (by rw [e1]; exact Nat.add_le_add_right h 5)

/-- The main loop: from bits t (most significant first) and u = onesL k. -/
theorem bu_tail (xs : List (List Bool)) (q : List IIns) (o s t u v e : Nat) (he : BUAt q o s t u v e)
    (hd : Dist4 s t u v) :
    forall (lt : List Bool) (k : Nat) (y : Nat -> List Bool), y t = lt -> y u = onesL k -> y v = [] ->
      Exists fun N => Exists fun z => N + 10 * k <= 10 * msbV lt k + 5 * lt.length + 1 /\
        IRuns xs q N (o + 5) y e z /\ z t = [] /\ z u = onesL (msbV lt k) /\ z v = [] /\
        forall i, Nat.beq i t = false -> Nat.beq i u = false -> Nat.beq i v = false -> z i = y i
  | [], k, y, ht, hu, hv => ⟨1, y, Nat.le_trans (Nat.le_of_eq (Nat.add_comm 1 (10 * k))) (Nat.le_refl _),
      irun1_pop_nil xs q (o + 5) t e _ _ he.i5 y ht, ht, hu, hv, fun _ _ _ _ => rfl⟩
  | c :: lt, k, y, ht, hu, hv => by
    have hut : Nat.beq u t = false := hcd' u t hd.tu
    have hvt : Nat.beq v t = false := hcd' v t hd.tv
    have hvu : Nat.beq v u = false := hcd' v u hd.uv
    have s1 := irun1_pop_cons xs q (o + 5) t e (o + 6) (o + 13) he.i5 y c lt ht
    let y1 := upd y t lt
    have u1 : y1 u = onesL k := by show upd y t _ u = _; rw [upd_other y t u _ hut]; exact hu
    have v1 : y1 v = onesL 0 := by show upd y t _ v = _; rw [upd_other y t v _ hvt]; exact hv
    have k1 : forall i, Nat.beq i t = false -> y1 i = y i := fun i h => upd_other y t i _ h
    cases c with
    | false =>
      obtain ⟨z1, R1, z1u, z1v, z1k⟩ := dbl_run xs q (o + 6) (o + 10) u v hd.uv he.i6 he.i7 he.i8 he.i9 k 0 y1 u1 v1
      obtain ⟨z2, R2, z2v, z2u, z2k⟩ := back_run xs q (o + 10) (o + 5) u v hd.uv he.i10 he.i11 he.i12 (0 + k + k) 0 z1 z1v z1u
      have t2 : z2 t = lt := by rw [z2k t hd.tu hd.tv, z1k t hd.tu hd.tv]; exact upd_same y t lt
      have u2 : z2 u = onesL (2 * k + bv false) := by rw [z2u]; exact congrArg onesL (by show 0 + (0 + k + k) = 2 * k + 0; lib_nat)
      obtain ⟨N, z, hN, R, zt, zu, zv, zk⟩ := bu_tail xs q o s t u v e he hd lt (2 * k + bv false) z2 t2 u2 z2v
      refine ⟨1 + ((4 * k + 1) + ((3 * (0 + k + k) + 1) + N)), z, ?_,
        iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q _ N _ _ _ _ _ _ R2 R)),
        zt, zu, zv, ?_⟩
      · have b := e_bit k 0 N (msbV lt (2 * k + bv false)) lt.length hN
        have e3 : 1 + ((4 * k + 1) + ((3 * (0 + k + k) + 1) + N)) + 10 * k + 2
            = 1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k + 0)) + 1 + N))) + 10 * k := by lib_nat
        exact Nat.le_trans (Nat.le_add_right _ 2) (Nat.le_trans (Nat.le_of_eq e3) b)
      · intro i h1 h2 h3; rw [zk i h1 h2 h3, z2k i h2 h3, z1k i h2 h3]; exact k1 i h1
    | true =>
      obtain ⟨z1, R1, z1u, z1v, z1k⟩ := dbl_run xs q (o + 13) (o + 17) u v hd.uv he.i13 he.i14 he.i15 he.i16 k 0 y1 u1 v1
      have s2 := irun1_push xs q (o + 17) u true he.i17 z1
      rw [z1u] at s2
      let z1' := upd z1 u [true]
      have s3 := irun1_jmp xs q (o + 18) (o + 10) he.i18 z1'
      have v1' : z1' v = onesL (0 + k + k) := by show upd z1 u _ v = _; rw [upd_other z1 u v _ hvu]; exact z1v
      obtain ⟨z2, R2, z2v, z2u, z2k⟩ :=
        back_run xs q (o + 10) (o + 5) u v hd.uv he.i10 he.i11 he.i12 (0 + k + k) 1 z1' v1' (upd_same z1 u _)
      have t2 : z2 t = lt := by
        rw [z2k t hd.tu hd.tv]
        show upd z1 u _ t = lt; rw [upd_other z1 u t _ hd.tu, z1k t hd.tu hd.tv]; exact upd_same y t lt
      have u2 : z2 u = onesL (2 * k + bv true) := by rw [z2u]; exact congrArg onesL (by show 1 + (0 + k + k) = 2 * k + 1; lib_nat)
      obtain ⟨N, z, hN, R, zt, zu, zv, zk⟩ := bu_tail xs q o s t u v e he hd lt (2 * k + bv true) z2 t2 u2 z2v
      refine ⟨1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k) + 1) + N))), z, ?_,
        iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q _ _ _ _ _ _ _ _ R1 (iruns_seq xs q 2 _ _ _ _ _ _ _
          (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 s3) (iruns_seq xs q _ N _ _ _ _ _ _ R2 R))),
        zt, zu, zv, ?_⟩
      · have b := e_bit k 1 N (msbV lt (2 * k + bv true)) lt.length hN
        have e3 : 1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k) + 1) + N))) + 10 * k + 3
            = 1 + ((4 * k + 1) + (2 + ((3 * (0 + k + k + 1)) + 1 + N))) + 10 * k := by lib_nat
        exact Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_trans (Nat.le_of_eq e3) b)
      · intro i h1 h2 h3; rw [zk i h1 h2 h3, z2k i h2 h3]
        show upd z1 u _ i = y i; rw [upd_other z1 u i _ h2, z1k i h2 h3]; exact k1 i h1

/-- Reversing s onto t. -/
theorem rev_run (xs : List (List Bool)) (q : List IIns) (o s t u v e : Nat) (he : BUAt q o s t u v e)
    (hd : Dist4 s t u v) :
    forall (l lt : List Bool) (y : Nat -> List Bool), y s = l -> y t = lt ->
      Exists fun z => IRuns xs q (3 * l.length + 1) o y (o + 5) z /\ z s = [] /\ z t = rA l lt /\
        forall i, Nat.beq i s = false -> Nat.beq i t = false -> z i = y i
  | [], lt, y, hs, ht => ⟨y, irun1_pop_nil xs q o s (o + 5) _ _ he.i0 y hs, hs, ht, fun _ _ _ => rfl⟩
  | c :: l, lt, y, hs, ht => by
    have hts : Nat.beq t s = false := hcd' t s hd.st
    have s1 := irun1_pop_cons xs q o s (o + 5) (o + 1) (o + 3) he.i0 y c l hs
    let y1 := upd y s l
    have t1 : y1 t = lt := by show upd y s _ t = _; rw [upd_other y s t _ hts]; exact ht
    let y2 := upd y1 t (c :: lt)
    have s2' : y2 s = l := by show upd y1 t _ s = _; rw [upd_other y1 t s _ hd.st]; exact upd_same y s l
    have mid : IRuns xs q (1 + (1 + 1)) o y o y2 := by
      cases c with
      | false =>
        have s2 := irun1_push xs q (o + 1) t false he.i1 y1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 2) o he.i2 y2))
      | true =>
        have s2 := irun1_push xs q (o + 3) t true he.i3 y1
        rw [t1] at s2
        exact iruns_seq xs q 1 _ _ _ _ _ _ _ s1 (iruns_seq xs q 1 1 _ _ _ _ _ _ s2 (irun1_jmp xs q (o + 4) o he.i4 y2))
    obtain ⟨z, R, zs, zt, zk⟩ := rev_run xs q o s t u v e he hd l (c :: lt) y2 s2' (upd_same y1 t _)
    refine ⟨z, ?_, zs, zt, fun i h1 h2 => ?_⟩
    · have e : 3 * (l.length + 1) + 1 = (1 + (1 + 1)) + (3 * l.length + 1) := by lib_nat
      show IRuns xs q (3 * (l.length + 1) + 1) o y (o + 5) z
      rw [e]; exact iruns_seq xs q _ _ _ _ _ _ _ _ mid R
    · rw [zk i h1 h2]
      show upd y1 t _ i = y i; rw [upd_other y1 t i _ h2]; exact upd_other y s i _ h1

/-- Binary to unary. -/
theorem bu_run (xs : List (List Bool)) (q : List IIns) (o s t u v e : Nat) (he : BUAt q o s t u v e)
    (hd : Dist4 s t u v) (l : List Bool) (y : Nat -> List Bool) (hs : y s = l) (ht : y t = []) (hu : y u = [])
    (hv : y v = []) :
    Exists fun N => Exists fun z => N <= 10 * binV l + 8 * l.length + 2 /\ IRuns xs q N o y e z /\
      z s = [] /\ z t = [] /\ z u = onesL (binV l) /\ z v = [] /\
      forall i, Nat.beq i s = false -> Nat.beq i t = false -> Nat.beq i u = false -> Nat.beq i v = false -> z i = y i := by
  obtain ⟨z1, R1, z1s, z1t, z1k⟩ := rev_run xs q o s t u v e he hd l [] y hs ht
  have u1 : z1 u = onesL 0 := by rw [z1k u (hcd' u s hd.su) (hcd' u t hd.tu)]; exact hu
  have v1 : z1 v = [] := by rw [z1k v (hcd' v s hd.sv) (hcd' v t hd.tv)]; exact hv
  obtain ⟨N, z, hN, R, zt, zu, zv, zk⟩ := bu_tail xs q o s t u v e he hd (rA l []) 0 z1 z1t u1 v1
  rw [msbV_rA] at hN zu
  rw [len_rA] at hN
  refine ⟨3 * l.length + 1 + N, z, ?_, iruns_seq xs q _ N _ _ _ _ _ _ R1 R, ?_, zt, zu, zv, ?_⟩
  · have e : 10 * binV l + 8 * l.length + 2 = 3 * l.length + 1 + (10 * binV l + 5 * (l.length + 0) + 1) := by lib_nat
    rw [e]; exact Nat.add_le_add_left (Nat.le_trans (Nat.le_add_right N _) hN) _
  · rw [zk s hd.st hd.su hd.sv]; exact z1s
  · intro i h1 h2 h3 h4; rw [zk i h2 h3 h4, z1k i h1 h2]

end Found.Pnp1323

#print axioms Found.Pnp1323.e_msb
#print axioms Found.Pnp1323.msbV_gen
#print axioms Found.Pnp1323.msbV_rA
#print axioms Found.Pnp1323.dbl_run
#print axioms Found.Pnp1323.back_run
#print axioms Found.Pnp1323.e_bit
#print axioms Found.Pnp1323.bu_tail
#print axioms Found.Pnp1323.rev_run
#print axioms Found.Pnp1323.bu_run
