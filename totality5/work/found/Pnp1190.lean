/-
  T330 piece 1190. found/Pnp1190 -- the first part of the pre-check (route (a)-2, PNP_MAP note 91
  progress 14, step (s4c): PreAt q o b m Fail Ex lays out the pre-check after the setup stage: the
  length loop of Pnp1100 puts |s| ones on the budget register 57 (index 58, scratch 59), 58 is
  cleared, Z = p + S + 2 is built on 60 from the program size on 54 and the scan sum on 53, T is
  copied from 19 to the level register b, Z is copied to the level registers b + 2 (i + 1) (i < m),
  then the nested loops of Pnp1181 spend from 57, and 57 is cleared at the end. pre_common runs the
  part up to the nested loops: within B8 steps (linear in |s|, S, p, T and m Z) it reaches the
  loops with 57 = |s| ones, 60 = Z ones, the level registers in the state Inv of Pnp1181 and every
  other register kept).

  oN, oK, PreAt, Pre0, Oth, B8, bg, bgl, inv_of, pre_common.
    * oN, oK, PreAt, Pre0, Oth, B8; bg, bgl, ul_ge, vl_ge, inv_of, pre_common.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1189
import found.Pnp1186
import found.Pnp1185
import found.Pnp1100
import found.Pnp861
import found.Pnp1016
import found.Pnp868
import found.Pnp1113

namespace Found.Pnp1190

open Found.Pnp20 (upd upd_same upd_other)
open Found.Pnp774 (IIns inthI binV)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp801 (irun1_push)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp831 (beq_symm)
open Found.Pnp850 (DupAt dup_run)
open Found.Pnp861 (ClrAt clr_run)
open Found.Pnp1100 (LenAt len_loop)
open Found.Pnp1181 (NestAt sp Kn Inv)
open Found.Pnp1185 (ul vl)
open Found.Pnp1186 (DupChain chain_run)
open Found.Owf72 (beq_lt beq_gt)

def oN (o m : Nat) : Nat := o + 34 + 7 * m
def oK (o m : Nat) : Nat := o + 34 + 7 * m + 8 * m + 7

structure PreAt (q : List IIns) (o b m Fail Ex : Nat) : Prop where
  ln : LenAt q o 0 58 59 57 (o + 10)
  c1 : ClrAt q (o + 10) 58 (o + 11)
  d1 : DupAt q (o + 11) 53 60 61
  d2 : DupAt q (o + 18) 54 60 61
  p1 : inthI q (o + 25) = some (.base (.push 60 true))
  p2 : inthI q (o + 26) = some (.base (.push 60 true))
  d3 : DupAt q (o + 27) 19 b 61
  ch : DupChain q 60 61 (fun i => ul b (i + 1)) (o + 34) m
  ns : NestAt q 57 Fail (ul b) (vl b) (oN o m) m (oK o m)
  c2 : ClrAt q (oK o m) 57 Ex

/-- The state the pre-check starts from. -/
def Pre0 (b m S p T : Nat) (x : Nat -> List Bool) : Prop :=
  x 57 = [] /\ x 58 = [] /\ x 59 = [] /\ x 60 = [] /\ x 61 = [] /\ x 53 = trs S /\ x 54 = trs p /\ x 19 = trs T /\
    forall k, k <= m -> x (ul b k) = [] /\ x (vl b k) = []

/-- The registers the pre-check does not touch. -/
def Oth (b m j : Nat) : Prop :=
  Nat.beq j 57 = false /\ Nat.beq j 58 = false /\ Nat.beq j 59 = false /\ Nat.beq j 60 = false /\ Nat.beq j 61 = false /\
    Nat.beq j 53 = false /\ Nat.beq j 54 = false /\ Nat.beq j 19 = false /\
    forall k, k <= m -> Nat.beq j (ul b k) = false /\ Nat.beq j (vl b k) = false

def B8 (n S p T Z m : Nat) : Nat :=
  (12 * n + 1) + (12 * n + 2) + (7 * S + 2) + (7 * p + 2) + 1 + 1 + (7 * T + 2) + m * (7 * Z + 2)

theorem bg (b j c : Nat) (hb : 62 <= b) (hc : c < 62) (hj : b <= j) : Nat.beq j c = false :=
  beq_gt j c (Nat.lt_of_lt_of_le hc (Nat.le_trans hb hj))

theorem bgl (b j c : Nat) (hb : 62 <= b) (hc : c < 62) (hj : b <= j) : Nat.beq c j = false :=
  beq_lt c j (Nat.lt_of_lt_of_le hc (Nat.le_trans hb hj))

theorem lt62 (c : Nat) (h : Nat.ble (c + 1) 62 = true) : c < 62 := Nat.le_of_ble_eq_true h

theorem ne_vu (b i j : Nat) : Nat.beq (b + 2 * i + 1) (b + 2 * j) = false := by
  cases Nat.lt_or_ge i j with
  | inl h => exact beq_lt _ _ (Nat.le_trans (Nat.le_refl (b + 2 * (i + 1))) (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) b))
  | inr h => exact beq_gt _ _ (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) b))

theorem ul_ge (b k : Nat) : b <= ul b k := Found.Pnp1185.le_u b k

theorem vl_ge (b k : Nat) : b <= vl b k := Nat.le_succ_of_le (Found.Pnp1185.le_u b k)

theorem inv_of (u v : Nat -> Nat) (T Z : Nat) (x : Nat -> List Bool) (h0 : x (u 0) = trs T) (h1 : x (v 0) = []) :
    forall m, (forall i, i < m -> x (u (i + 1)) = trs Z /\ x (v (i + 1)) = []) -> Inv u v T Z m x
  | 0, _ => ⟨h0, h1⟩
  | m + 1, h => ⟨h m (Nat.lt_succ_self m), inv_of u v T Z x h0 h1 m (fun i hi => h i (Nat.lt_succ_of_lt hi))⟩

theorem n1_le (N1 n o1 o2 : Nat) (h : N1 + 6 * o1 <= 12 * n + 1 + 6 * o2) (h2 : o2 = 0) : N1 <= 12 * n + 1 := by
  rw [h2, Nat.mul_zero, Nat.add_zero] at h
  exact Nat.le_trans (Nat.le_add_right N1 _) h

theorem pre_common (xs : List (List Bool)) (q : List IIns) (o b m Fail Ex : Nat) (h : PreAt q o b m Fail Ex)
    (hb : 62 <= b) (S p T n : Nat) (s : List Bool) (hs : nthS xs 0 = some s) (hn : s.length = n)
    (x : Nat -> List Bool) (hx : Pre0 b m S p T x) :
    Exists fun N => Exists fun y => N <= B8 n S p T (p + S + 2) m /\ IRuns xs q N o x (oN o m) y /\
      y 57 = trs n /\ y 58 = [] /\ y 59 = [] /\ y 60 = trs (p + S + 2) /\ y 61 = [] /\
      y 53 = trs S /\ y 54 = trs p /\ y 19 = trs T /\ Inv (ul b) (vl b) T (p + S + 2) m y /\
      forall j, Oth b m j -> y j = x j := by
  obtain ⟨x57, x58, x59, x60, x61, x53, x54, x19, xl⟩ := hx
  -- 1. the length loop
  obtain ⟨N1, y1, b1, R1, y1_57, _, y1_59, k1⟩ := len_loop xs q o 0 58 59 57 (o + 10) h.ln s hs rfl rfl rfl n x
    (by rw [x58, hn]; exact Nat.zero_add n) x59
  have b1' : N1 <= 12 * n + 1 := n1_le N1 n _ _ b1 (by rw [x58]; rfl)
  -- 2. clear the index
  obtain ⟨y2, R2, y2_58, k2⟩ := clr_run xs q (o + 10) 58 (o + 11) h.c1 (y1 58) y1 rfl
  have b2 : (y1 58).length + 1 <= 12 * n + 2 := by
    have l := Found.Pnp1016.iruns_len xs q N1 o (o + 10) x y1 R1 58
    rw [x58] at l
    exact Nat.succ_le_succ (Nat.le_trans l (by rw [show ([] : List Bool).length = 0 from rfl, Nat.zero_add]; exact b1'))
  have k12 : forall j, Nat.beq j 57 = false -> Nat.beq j 58 = false -> Nat.beq j 59 = false -> y2 j = x j :=
    fun j a1 a2 a3 => (k2 j a2).trans (k1 j a1 a2 a3)
  -- 3. Z on 60
  obtain ⟨y3, R3, y3_53, y3_60, y3_61, k3⟩ := dup_run xs q (o + 11) 53 60 61 h.d1 rfl rfl rfl S y2
    ((k12 53 rfl rfl rfl).trans x53) ((k12 61 rfl rfl rfl).trans x61)
  obtain ⟨y4, R4, y4_54, y4_60, y4_61, k4⟩ := dup_run xs q (o + 18) 54 60 61 h.d2 rfl rfl rfl p y3
    ((k3 54 rfl rfl rfl).trans ((k12 54 rfl rfl rfl).trans x54)) y3_61
  have R5 := irun1_push xs q (o + 25) 60 true h.p1 y4
  have R6 := irun1_push xs q (o + 26) 60 true h.p2 (upd y4 60 (true :: y4 60))
  let y6 := upd (upd y4 60 (true :: y4 60)) 60 (true :: (upd y4 60 (true :: y4 60)) 60)
  have k6 : forall j, Nat.beq j 60 = false -> y6 j = y4 j :=
    fun j hj => (upd_other _ 60 j _ hj).trans (upd_other y4 60 j _ hj)
  have y6_60 : y6 60 = trs (p + S + 2) := by
    show (upd (upd y4 60 (true :: y4 60)) 60 (true :: (upd y4 60 (true :: y4 60)) 60)) 60 = true :: true :: trs (p + S)
    rw [upd_same, upd_same, y4_60, y3_60, (k12 60 rfl rfl rfl).trans x60, Found.Pnp1113.trs_app,
      Found.Pnp785.app_nil']
  -- the registers that steps 1 to 6 do not touch
  have k16 : forall j, Nat.beq j 57 = false -> Nat.beq j 58 = false -> Nat.beq j 59 = false -> Nat.beq j 60 = false ->
      Nat.beq j 61 = false -> Nat.beq j 53 = false -> Nat.beq j 54 = false -> y6 j = x j :=
    fun j a57 a58 a59 a60 a61 a53 a54 => (k6 j a60).trans ((k4 j a54 a60 a61).trans ((k3 j a53 a60 a61).trans (k12 j a57 a58 a59)))
  have hbb : forall j, b <= j -> Nat.beq j 57 = false /\ Nat.beq j 58 = false /\ Nat.beq j 59 = false /\
      Nat.beq j 60 = false /\ Nat.beq j 61 = false /\ Nat.beq j 53 = false /\ Nat.beq j 54 = false /\ Nat.beq j 19 = false :=
    fun j hj => ⟨bg b j 57 hb (lt62 _ rfl) hj, bg b j 58 hb (lt62 _ rfl) hj, bg b j 59 hb (lt62 _ rfl) hj,
      bg b j 60 hb (lt62 _ rfl) hj, bg b j 61 hb (lt62 _ rfl) hj, bg b j 53 hb (lt62 _ rfl) hj, bg b j 54 hb (lt62 _ rfl) hj,
      bg b j 19 hb (lt62 _ rfl) hj⟩
  have k16b : forall j, b <= j -> y6 j = x j := fun j hj => by
    obtain ⟨a57, a58, a59, a60, a61, a53, a54, _⟩ := hbb j hj
    exact k16 j a57 a58 a59 a60 a61 a53 a54
  -- 7. T on the level register b
  have y6_19 : y6 19 = trs T := (k16 19 rfl rfl rfl rfl rfl rfl rfl).trans x19
  have y6_61 : y6 61 = [] := (k6 61 rfl).trans y4_61
  have hb19 : Nat.beq 19 b = false := bgl b b 19 hb (lt62 _ rfl) (Nat.le_refl b)
  have hb61 : Nat.beq b 61 = false := bg b b 61 hb (lt62 _ rfl) (Nat.le_refl b)
  obtain ⟨y7, R7, y7_19, y7_b, y7_61, k7⟩ := dup_run xs q (o + 27) 19 b 61 h.d3 hb19 rfl hb61 T y6 y6_19 y6_61
  have y7_60 : y7 60 = trs (p + S + 2) := (k7 60 rfl (bgl b b 60 hb (lt62 _ rfl) (Nat.le_refl b)) rfl).trans y6_60
  -- 8. Z on the level registers b + 2 (i + 1)
  have hd : forall i, i < m -> Nat.beq 60 (ul b (i + 1)) = false /\ Nat.beq (ul b (i + 1)) 61 = false :=
    fun i _ => ⟨bgl b _ 60 hb (lt62 _ rfl) (ul_ge b _), bg b _ 61 hb (lt62 _ rfl) (ul_ge b _)⟩
  have hp : forall i j, i < j -> j < m -> Nat.beq (ul b (i + 1)) (ul b (j + 1)) = false :=
    fun i j hij _ => beq_lt _ _ (Found.Pnp1185.lt_u b (i + 1) j hij)
  obtain ⟨y8, R8, y8_60, y8_61, y8_l, k8⟩ := chain_run xs q 60 61 (fun i => ul b (i + 1)) (p + S + 2) rfl m (o + 34)
    h.ch hd hp y7 y7_60 y7_61
  -- registers at or above b other than the copied ones
  have hbl : forall j, b <= j -> Nat.beq j b = false -> (forall i, i < m -> Nat.beq j (ul b (i + 1)) = false) -> y8 j = x j :=
    fun j hj jb ji => by
      obtain ⟨a57, a58, a59, a60, a61, a53, a54, a19⟩ := hbb j hj
      exact (k8 j a60 a61 ji).trans ((k7 j a19 jb a61).trans (k16b j hj))
  -- registers below 62 other than those of the pre-check
  have hsm : forall j, Nat.beq j 57 = false -> Nat.beq j 58 = false -> Nat.beq j 59 = false -> Nat.beq j 60 = false ->
      Nat.beq j 61 = false -> Nat.beq j 53 = false -> Nat.beq j 54 = false -> Nat.beq j 19 = false -> Nat.beq j b = false ->
      (forall i, i < m -> Nat.beq j (ul b (i + 1)) = false) -> y8 j = x j :=
    fun j a57 a58 a59 a60 a61 a53 a54 a19 jb ji =>
      (k8 j a60 a61 ji).trans ((k7 j a19 jb a61).trans (k16 j a57 a58 a59 a60 a61 a53 a54))
  have nb : forall c, c < 62 -> Nat.beq c b = false /\ forall i, i < m -> Nat.beq c (ul b (i + 1)) = false :=
    fun c hc => ⟨bgl b b c hb hc (Nat.le_refl b), fun i _ => bgl b _ c hb hc (ul_ge b _)⟩
  refine ⟨_, y8, ?_, iruns_seq xs q _ _ o (o + 34) (oN o m) x y7 y8
    (iruns_seq xs q _ _ o (o + 27) (o + 34) x y6 y7
      (iruns_seq xs q _ 1 o (o + 26) (o + 27) x _ y6
        (iruns_seq xs q _ 1 o (o + 25) (o + 26) x y4 _
          (iruns_seq xs q _ _ o (o + 18) (o + 25) x y3 y4
            (iruns_seq xs q _ _ o (o + 11) (o + 18) x y2 y3
              (iruns_seq xs q N1 _ o (o + 10) (o + 11) x y1 y2 R1 R2) R3) R4) R5) R6) R7) R8, ?_, ?_, ?_, y8_60, y8_61,
    ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add b1' b2) _) _) _) _) _) _
  · exact (k8 57 rfl rfl (nb 57 (lt62 _ rfl)).2).trans ((k7 57 rfl (nb 57 (lt62 _ rfl)).1 rfl).trans ((k6 57 rfl).trans
      ((k4 57 rfl rfl rfl).trans ((k3 57 rfl rfl rfl).trans ((k2 57 rfl).trans (y1_57.trans (by rw [x57]; exact Found.Pnp785.app_nil' _)))))))
  · exact (k8 58 rfl rfl (nb 58 (lt62 _ rfl)).2).trans ((k7 58 rfl (nb 58 (lt62 _ rfl)).1 rfl).trans ((k6 58 rfl).trans
      ((k4 58 rfl rfl rfl).trans ((k3 58 rfl rfl rfl).trans y2_58))))
  · exact (k8 59 rfl rfl (nb 59 (lt62 _ rfl)).2).trans ((k7 59 rfl (nb 59 (lt62 _ rfl)).1 rfl).trans ((k6 59 rfl).trans
      ((k4 59 rfl rfl rfl).trans ((k3 59 rfl rfl rfl).trans ((k2 59 rfl).trans y1_59)))))
  · exact (k8 53 rfl rfl (nb 53 (lt62 _ rfl)).2).trans ((k7 53 rfl (nb 53 (lt62 _ rfl)).1 rfl).trans ((k6 53 rfl).trans
      ((k4 53 rfl rfl rfl).trans y3_53)))
  · exact (k8 54 rfl rfl (nb 54 (lt62 _ rfl)).2).trans ((k7 54 rfl (nb 54 (lt62 _ rfl)).1 rfl).trans ((k6 54 rfl).trans y4_54))
  · exact (k8 19 rfl rfl (nb 19 (lt62 _ rfl)).2).trans y7_19
  · refine inv_of (ul b) (vl b) T (p + S + 2) y8 ?_ ?_ m ?_
    · show y8 b = trs T
      have bb : forall i, i < m -> Nat.beq b (ul b (i + 1)) = false :=
        fun i _ => beq_lt _ _ (Found.Pnp1185.lt_u b 0 i (Nat.zero_le i))
      rw [k8 b (bg b b 60 hb (lt62 _ rfl) (Nat.le_refl b)) hb61 bb, y7_b, k16b b (Nat.le_refl b)]
      have x0 : x b = [] := (xl 0 (Nat.zero_le m)).1
      rw [x0]
      exact Found.Pnp785.app_nil' _
    · exact (hbl (vl b 0) (vl_ge b 0) (beq_gt _ _ (Nat.lt_succ_self b)) (fun i _ => ne_vu b 0 (i + 1))).trans
        (xl 0 (Nat.zero_le m)).2
    · intro i hi
      have hu : b <= ul b (i + 1) := ul_ge b (i + 1)
      have ub : Nat.beq (ul b (i + 1)) b = false :=
        beq_gt _ _ (Found.Pnp1185.lt_u b 0 i (Nat.zero_le i))
      refine ⟨?_, ?_⟩
      · rw [y8_l i hi, k7 _ (hbb _ hu).2.2.2.2.2.2.2 ub (hbb _ hu).2.2.2.2.1, k16b _ hu,
          (xl (i + 1) (Nat.succ_le_of_lt hi)).1]
        exact Found.Pnp785.app_nil' _
      · exact (hbl (vl b (i + 1)) (vl_ge b (i + 1))
          (beq_gt _ _ (Nat.lt_succ_of_le (Nat.add_le_add_left (Nat.zero_le _) b))) (fun i' _ => ne_vu b (i + 1) (i' + 1))).trans
          (xl (i + 1) (Nat.succ_le_of_lt hi)).2
  · intro j hj
    obtain ⟨a57, a58, a59, a60, a61, a53, a54, a19, al⟩ := hj
    exact hsm j a57 a58 a59 a60 a61 a53 a54 a19 (al 0 (Nat.zero_le m)).1 (fun i hi => (al (i + 1) (Nat.succ_le_of_lt hi)).1)

end Found.Pnp1190

#print axioms Found.Pnp1190.bg
#print axioms Found.Pnp1190.bgl
#print axioms Found.Pnp1190.lt62
#print axioms Found.Pnp1190.ne_vu
#print axioms Found.Pnp1190.ul_ge
#print axioms Found.Pnp1190.vl_ge
#print axioms Found.Pnp1190.inv_of
#print axioms Found.Pnp1190.n1_le
#print axioms Found.Pnp1190.pre_common
