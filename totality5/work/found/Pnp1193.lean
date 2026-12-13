/-
  T330 piece 1193. found/Pnp1193 -- the diagonal simulator with the pre-check as one run (route
  (a)-2, PNP_MAP note 91 progress 14, step (s5): a jump at o0 to the new setup stage of Pnp1180, the
  pre-check of Pnp1191 at its end, the universal check at the pre-check's exit o, and the output
  block of Pnp1112 whose accepting entry Bd is also the Fail exit of the pre-check. On strings whose
  string 0 is encP P (unA (T' + 1) rest) with P in the normal form: if the input length n is at
  least sp (T' + 1) Z m (Z = |P| + sumF P + 2), the run ends at Ex with output false when C holds and
  true when it fails, within 1 + SB + PB + Bu + (M + Bu + 3) steps, where the register length bound
  M only has to cover the setup bound SB and Z + T' + 1 (sim_pass); if n is below, it ends at Ex
  with output true within 1 + SB + (B8 + Af m n + Bf m) + (SB + 3) steps (sim_fail)).

  allLt, memN_lt, oth_of, SimAt2, SB2, sim_pass, sim_fail.
    * allLt, SimAt2, SB2; memN_lt, nil_lt, oth_of, pre0_of, sim_pass, sim_fail.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1192
import found.Pnp1180
import found.Pnp1124

namespace Found.Pnp1193

open Found.Pnp760 (unA)
open Found.Pnp774 (IIns)
open Found.Pnp799 (IRuns iruns_seq)
open Found.Pnp805 (nthS)
open Found.Pnp810 (trs)
open Found.Pnp822 (encP)
open Found.Pnp843 (costF)
open Found.Pnp847 (costP)
open Found.Pnp778 (emp)
open Found.Pnp987 (memN NilR StartOk)
open Found.Pnp951 (LInv)
open Found.Pnp1011 (StageSpecB)
open Found.Pnp1112 (OutAt out_acc out_rej)
open Found.Pnp1124 (JAt)
open Found.Pnp1174 (sumF)
open Found.Pnp1180 (SetupAt2 setup_run2)
open Found.Pnp1181 (sp Kn Inv)
open Found.Pnp1185 (ul vl)
open Found.Pnp1189 (Af Bf)
open Found.Pnp1190 (PreAt Pre0 Oth B8 bgl ul_ge vl_ge lt62)
open Found.Pnp1191 (pre_pass pre_fail)
open Found.Pnp1192 (pre_len)
open Found.Owf72 (beq_gt)

def allLt (c : Nat) : List Nat -> Bool
  | [] => true
  | a :: l => Nat.blt a c && allLt c l

theorem and_l (a b : Bool) (h : (a && b) = true) : a = true /\ b = true := by
  cases a <;> cases b
  all_goals first | exact ⟨rfl, rfl⟩ | exact absurd h (fun e => Bool.noConfusion e)

theorem memN_lt (r c : Nat) : forall l, memN r l = true -> allLt c l = true -> r < c
  | [], h, _ => Bool.noConfusion h
  | a :: l, h, hl => by
    have hl2 := and_l _ _ hl
    cases e : Nat.beq r a with
    | true => rw [Nat.eq_of_beq_eq_true e]; exact Nat.le_of_ble_eq_true hl2.1
    | false =>
      have h' : (Nat.beq r a || memN r l) = true := h
      rw [e] at h'
      exact memN_lt r c l h' hl2.2

theorem nil_lt (r : Nat) (h : NilR r = true) : r < 28 := memN_lt r 28 _ h rfl

theorem oth_of (b m j : Nat) (hb : 62 <= b) (hj : j < 62) (e57 : Nat.beq j 57 = false) (e58 : Nat.beq j 58 = false)
    (e59 : Nat.beq j 59 = false) (e60 : Nat.beq j 60 = false) (e61 : Nat.beq j 61 = false) (e53 : Nat.beq j 53 = false)
    (e54 : Nat.beq j 54 = false) (e19 : Nat.beq j 19 = false) : Oth b m j :=
  ⟨e57, e58, e59, e60, e61, e53, e54, e19, fun k _ => ⟨bgl b _ j hb hj (ul_ge b k), bgl b _ j hb hj (vl_ge b k)⟩⟩

theorem oth_nil (b m r : Nat) (hb : 62 <= b) (h : NilR r = true) : Oth b m r :=
  oth_of b m r hb (Nat.lt_trans (nil_lt r h) (lt62 28 rfl)) (Found.Pnp1118.memN_ne r 57 _ h rfl)
    (Found.Pnp1118.memN_ne r 58 _ h rfl) (Found.Pnp1118.memN_ne r 59 _ h rfl) (Found.Pnp1118.memN_ne r 60 _ h rfl)
    (Found.Pnp1118.memN_ne r 61 _ h rfl) (Found.Pnp1118.memN_ne r 53 _ h rfl) (Found.Pnp1118.memN_ne r 54 _ h rfl)
    (Found.Pnp1118.memN_ne r 19 _ h rfl)

structure SimAt2 (q : List IIns) (o0 oS E Bad X A B Pp Pq Pj Pr b m o o3 Ex Bd : Nat) : Prop where
  en : JAt q o0 oS
  st : SetupAt2 q oS E Bad X A B Pp Pq Pj Pr
  pre : PreAt q (E + 28 + 21 + 85 + 21 + 85) b m Bd o
  out : OutAt q Bd o3 Ex

/-- The step bound of the new setup stage. -/
def SB2 (w K a c : Nat) (P : List IIns) (T : Nat) : Nat :=
  costP P + P.length + 1 + 9 + (12 * T + 10) + (4 * T + 1) + (27 + costF [w, K, 1, 1, 1] + 27 + costF [a, c, 2, 2, 2])

theorem pre0_of (b m S p T : Nat) (hb : 62 <= b) (y : Nat -> List Bool) (hi : forall r, 57 <= r -> y r = [])
    (h53 : y 53 = trs S) (h54 : y 54 = trs p) (h19 : y 19 = trs T) : Pre0 b m S p T y :=
  ⟨hi 57 (Nat.le_refl 57), hi 58 (Nat.le_succ 57), hi 59 (Nat.le_of_ble_eq_true rfl), hi 60 (Nat.le_of_ble_eq_true rfl),
    hi 61 (Nat.le_of_ble_eq_true rfl), h53, h54, h19,
    fun k _ => ⟨hi _ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans hb (ul_ge b k))),
      hi _ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) (Nat.le_trans hb (vl_ge b k)))⟩⟩

def nf (w K a c : Nat) (P' : List IIns) : List IIns := .rdx w K 1 1 1 :: .rdx a c 2 2 2 :: P'

/-- The step bound of the passing pre-check. -/
def PB (n S p T m e : Nat) : Nat := B8 n S p T (p + S + 2) m + (Kn m * sp T (p + S + 2) m + 2) + (e + 1)

theorem len_emp (Ns : Nat) (y : Nat -> List Bool) (r : Nat) (h : (y r).length <= (emp r).length + Ns) : (y r).length <= Ns := by
  have e : (emp r).length = 0 := rfl
  rw [e, Nat.zero_add] at h
  exact h

section
variable (xs : List (List Bool)) (q : List IIns) (o0 oS E Bad X A B Pp Pq Pj Pr b m o o3 Ex Bd : Nat)
  (h : SimAt2 q o0 oS E Bad X A B Pp Pq Pj Pr b m o o3 Ex Bd) (hb : 62 <= b)
  (w K a c : Nat) (P' : List IIns) (T' : Nat) (rest : List Bool)
  (hk : nthS xs 0 = some (encP (nf w K a c P') (unA (T' + 1) rest)))

include h hb hk in
theorem sim_pass (e : Nat)
    (he : sp (T' + 1) ((nf w K a c P').length + sumF (nf w K a c P') + 2) m + e = (encP (nf w K a c P') (unA (T' + 1) rest)).length)
    (Post : (Nat -> List Bool) -> Prop) (C : Prop) (Bu M : Nat)
    (hM : SB2 w K a c (nf w K a c P') (T' + 1) + (((nf w K a c P').length + sumF (nf w K a c P') + 2) + (T' + 1)) <= M)
    (hU : forall x0 : Nat -> List Bool, StartOk w (T' + 1) x0 -> x0 35 = [] -> x0 9 = [] -> x0 40 = trs K ->
      StageSpecB xs q o o3 Bd
        (fun x => (LInv 30 31 32 2 33 34 w x0 0 x /\ x 34 = trs (T' + 1)) /\ forall r, (x r).length <= M) Post C Bu) :
    (C -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) m e +
        Bu + (M + Bu + 3) /\ IRuns xs q N o0 emp Ex y /\ Found.Owf4.outBit (y 16) = false) /\
    ((C -> False) -> Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
        PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) m e +
        Bu + (M + Bu + 3) /\ IRuns xs q N o0 emp Ex y /\ Found.Owf4.outBit (y 16) = true) := by
  have R0 := Found.Pnp801.irun1_jmp xs q o0 oS h.en.j emp
  obtain ⟨Ns, ys, bs, Rs, y2, y40, y19, y34, y53, y54, yN, y9, y30, y31, y32, y33, y35, yhi⟩ :=
    setup_run2 xs q oS E Bad X A B Pp Pq Pj Pr h.st w K a c P' (T' + 1) rest hk
  have hx := pre0_of b m (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) hb ys yhi y53 y54 y19
  obtain ⟨Np, yp, bp, Rp, _, _, _, p60, _, _, _, p19, piv, pk⟩ := pre_pass xs q (E + 28 + 21 + 85 + 21 + 85) b m Bd o h.pre hb
    (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) _ e _ hk rfl he ys hx
  have ok : forall j, Nat.ble (j + 1) 62 = true -> Nat.beq j 57 = false -> Nat.beq j 58 = false -> Nat.beq j 59 = false ->
      Nat.beq j 60 = false -> Nat.beq j 61 = false -> Nat.beq j 53 = false -> Nat.beq j 54 = false -> Nat.beq j 19 = false ->
      yp j = ys j :=
    fun j hj a1 a2 a3 a4 a5 a6 a7 a8 => pk j (oth_of b m j hb (Nat.le_of_ble_eq_true hj) a1 a2 a3 a4 a5 a6 a7 a8)
  obtain ⟨st, li⟩ := Found.Pnp1119.start_of_setup w T' yp ((ok 2 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y2) p19
    ((ok 34 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y34) (fun r hr => (pk r (oth_nil b m r hb hr)).trans (yN r hr))
    ((ok 30 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y30) ((ok 31 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y31)
    ((ok 32 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y32) ((ok 33 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y33)
  have hS := hU yp st ((ok 35 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y35) ((ok 9 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y9)
    ((ok 40 rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans y40)
  have lenp : forall r, (yp r).length <= M := fun r => by
    have l1 := pre_len b m (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) _ ys yp hx
      (by assumption) (by assumption) (by assumption) p60 (by assumption) (by assumption) (by assumption) p19 piv pk r
    have l2 := len_emp Ns ys r (Found.Pnp1016.iruns_len xs q Ns oS _ emp ys Rs r)
    exact Nat.le_trans l1 (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans l2 bs) _) hM)
  have pre : (LInv 30 31 32 2 33 34 w yp 0 yp /\ yp 34 = trs (T' + 1)) /\ forall r, (yp r).length <= M := ⟨li, lenp⟩
  have RS : IRuns xs q (1 + Ns + Np) o0 emp o yp :=
    iruns_seq xs q _ Np o0 (E + 28 + 21 + 85 + 21 + 85) o emp ys yp (iruns_seq xs q 1 Ns o0 oS _ emp emp ys R0 Rs) Rp
  have len16 : forall (N o' : Nat) (y' : Nat -> List Bool), N <= Bu -> IRuns xs q N o yp o' y' -> (y' 16).length <= M + Bu :=
      fun N o' y' hN R => Nat.le_trans (Found.Pnp1016.iruns_len xs q N o o' yp y' R 16) (Nat.add_le_add (lenp 16) hN)
  have hsp : 1 + Ns + Np <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
      PB (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) m e :=
    Nat.add_le_add (Nat.add_le_add_left bs 1) bp
  constructor
  · intro hC
    obtain ⟨N, y', bN, R, _⟩ := hS.1 yp pre hC
    obtain ⟨z, Rz, oz, _⟩ := out_rej xs q Bd o3 Ex h.out y'
    refine ⟨1 + Ns + Np + N + ((y' 16).length + 1 + 1), z, ?_,
      iruns_seq xs q _ _ o0 o3 Ex emp y' z (iruns_seq xs q _ N o0 o o3 emp yp y' RS R) Rz, oz⟩
    exact Nat.add_le_add (Nat.add_le_add hsp bN)
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (len16 N _ y' bN R) 1) 1)
        (Nat.add_le_add_left (Nat.le_succ 2) (M + Bu)))
  · intro hC
    obtain ⟨N, y', bN, R⟩ := hS.2 yp pre hC
    obtain ⟨z, Rz, oz, _⟩ := out_acc xs q Bd o3 Ex h.out y'
    refine ⟨1 + Ns + Np + N + ((y' 16).length + 1 + 1 + 1), z, ?_,
      iruns_seq xs q _ _ o0 Bd Ex emp y' z (iruns_seq xs q _ N o0 o Bd emp yp y' RS R) Rz, oz⟩
    exact Nat.add_le_add (Nat.add_le_add hsp bN)
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (len16 N _ y' bN R) 1) 1) 1)

include h hb hk in
theorem sim_fail
    (hlt : (encP (nf w K a c P') (unA (T' + 1) rest)).length <
      sp (T' + 1) ((nf w K a c P').length + sumF (nf w K a c P') + 2) m) :
    Exists fun N => Exists fun y => N <= 1 + SB2 w K a c (nf w K a c P') (T' + 1) +
      (B8 (encP (nf w K a c P') (unA (T' + 1) rest)).length (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1)
          ((nf w K a c P').length + sumF (nf w K a c P') + 2) m +
        (Af m * (encP (nf w K a c P') (unA (T' + 1) rest)).length + Bf m)) +
      (SB2 w K a c (nf w K a c P') (T' + 1) + 3) /\ IRuns xs q N o0 emp Ex y /\ Found.Owf4.outBit (y 16) = true := by
  have R0 := Found.Pnp801.irun1_jmp xs q o0 oS h.en.j emp
  obtain ⟨Ns, ys, bs, Rs, _, _, _, _, y53, y54, _, _, _, _, _, _, _, yhi⟩ :=
    setup_run2 xs q oS E Bad X A B Pp Pq Pj Pr h.st w K a c P' (T' + 1) rest hk
  have y19 : ys 19 = trs (T' + 1) := by assumption
  have hx := pre0_of b m (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) hb ys yhi y53 y54 y19
  obtain ⟨Nf, yf, bf, Rf, kf⟩ := pre_fail xs q (E + 28 + 21 + 85 + 21 + 85) b m Bd o h.pre hb
    (sumF (nf w K a c P')) (nf w K a c P').length (T' + 1) _ _ hk rfl hlt ys hx
  obtain ⟨z, Rz, oz, _⟩ := out_acc xs q Bd o3 Ex h.out yf
  have l16 : (yf 16).length <= SB2 w K a c (nf w K a c P') (T' + 1) := by
    rw [kf 16 (oth_of b m 16 hb (lt62 16 rfl) rfl rfl rfl rfl rfl rfl rfl rfl)]
    exact Nat.le_trans (len_emp Ns ys 16 (Found.Pnp1016.iruns_len xs q Ns oS _ emp ys Rs 16)) bs
  refine ⟨1 + Ns + Nf + ((yf 16).length + 1 + 1 + 1), z, ?_,
    iruns_seq xs q _ _ o0 Bd Ex emp yf z
      (iruns_seq xs q _ Nf o0 (E + 28 + 21 + 85 + 21 + 85) Bd emp ys yf (iruns_seq xs q 1 Ns o0 oS _ emp emp ys R0 Rs) Rf) Rz, oz⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left bs 1) bf)
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right l16 1) 1) 1)

end

end Found.Pnp1193

#print axioms Found.Pnp1193.and_l
#print axioms Found.Pnp1193.memN_lt
#print axioms Found.Pnp1193.nil_lt
#print axioms Found.Pnp1193.oth_of
#print axioms Found.Pnp1193.oth_nil
#print axioms Found.Pnp1193.pre0_of
#print axioms Found.Pnp1193.len_emp
#print axioms Found.Pnp1193.sim_pass
#print axioms Found.Pnp1193.sim_fail
