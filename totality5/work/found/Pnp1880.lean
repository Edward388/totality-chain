/-
  T330 piece 1880. found/Pnp1880 -- the table reads depend on the input string only below a bound
  (route (a)-2, PNP_MAP note 91 progress 543, completeness step H9d1e25-8v): the checker reads the
  witness string k, which starts with the copy of the certificate y; the honest witness strings of
  different goal blocks agree on that copy and differ after it. Every table read of the table fact
  TFH (Pnp1877) is a W-bit read at an address binV (rA ps jv) with a table pointer ps and node bits jv
  of length at most W, so it lies below pw 2 (|ps| + W) + W (Bd). When two input lists agree on string
  k below Y (AgB), all such reads agree (rdL_agr, rdA_agr), and so do the own-cell readouts ownO, the
  claim-table loads lstC, the pc table pcTab, the claim codes Cof, the table values tvF and tv, the
  claim check okRC, and the table facts TabS and TabH move from one list to the other.

  AgB, Bd, rb_agr, rdL_agr, rdA_agr, ownO_agr, lstC_agr, pcTab_agr, cof_agr, tvF_agr, gLL_congrB, tv_agr,
  okRC_agr, tabS_agr, tabH_agr.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1879
import found.Pnp1877
import found.Pnp1276

namespace Found.Pnp1880

set_option autoImplicit false

open Found.Pnp20 (Cfg)
open Found.Pnp774 (IIns binV strAt)
open Found.Pnp1179 (pw)
open Found.Pnp1289 (rdL rb)
open Found.Pnp1294 (rA)
open Found.Pnp1385 (bitsW)
open Found.Pnp1350 (ownO)
open Found.Pnp1357 (fixC fldC)
open Found.Pnp1359 (lstC okRC)
open Found.Pnp1471 (Cof)

/-- Two input lists agree on string k below position Y. -/
def AgB (xs xs' : List (List Bool)) (k Y : Nat) : Prop :=
  forall p, p < Y -> strAt xs k p = strAt xs' k p

/-- A table pointer ps whose W-bit reads lie below Y. -/
def Bd (Y W : Nat) (ps : List Bool) : Prop := pw 2 (ps.length + W) + W <= Y

section
variable (xs xs' : List (List Bool)) (k Y : Nat) (hA : AgB xs xs' k Y)
include hA

theorem rb_agr (p : Nat) (hp : p < Y) : rb xs k p = rb xs' k p := by
  unfold rb
  rw [hA p hp]

theorem rdL_agr : forall (w pos : Nat) (acc : List Bool), pos + w <= Y -> rdL xs k pos w acc = rdL xs' k pos w acc
  | 0, _, _, _ => rfl
  | w + 1, pos, acc, h => by
    show rdL xs k (pos + 1) w (rb xs k pos :: acc) = rdL xs' k (pos + 1) w (rb xs' k pos :: acc)
    have hp : pos < Y := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (Nat.lt_succ_self pos) (Nat.succ_le_succ (Nat.le_add_right pos w))) h
    rw [rb_agr xs xs' k Y hA pos hp]
    exact rdL_agr w (pos + 1) _ (by rw [Nat.succ_add]; exact h)

theorem rdA_agr (W : Nat) (ps jv : List Bool) (hj : jv.length <= W) (hY : Bd Y W ps) (acc : List Bool) :
    rdL xs k (binV (rA ps jv)) W acc = rdL xs' k (binV (rA ps jv)) W acc := by
  apply rdL_agr xs xs' k Y hA
  have h1 : binV (rA ps jv) < pw 2 (ps.length + W) := by
    have a := Found.Pnp1373.binV_lt (rA ps jv)
    rw [Found.Pnp1294.len_rA] at a
    exact Nat.lt_of_lt_of_le a (Found.Pnp1276.pw_mono' _ _ (Nat.add_le_add_left hj _))
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt h1) W) hY

theorem ownO_agr (W : Nat) (ps jv : List Bool) (hj : jv.length <= W) (hY : Bd Y W ps) :
    ownO xs k W ps jv = ownO xs' k W ps jv :=
  rdA_agr xs xs' k Y hA W ps jv hj hY []

theorem lstC_agr (W : Nat) (psC ps jv : List Bool) (hj : jv.length <= W) (hC : Bd Y W psC) (hY : Bd Y W ps) :
    lstC xs k W psC ps jv = lstC xs' k W psC ps jv := by
  show rdL xs k (binV (rA ps (fldC (fixC (rdL xs k (binV (rA psC jv)) W []))))) W [] =
    rdL xs' k (binV (rA ps (fldC (fixC (rdL xs' k (binV (rA psC jv)) W []))))) W []
  rw [rdA_agr xs xs' k Y hA W psC jv hj hC []]
  apply rdA_agr xs xs' k Y hA W ps _ _ hY []
  have a := Found.Pnp1359.fld_le (rdL xs' k (binV (rA psC jv)) W [])
  rw [Found.Pnp1339.len_rdL] at a
  exact a

theorem pcTab_agr (W : Nat) (ps : List Bool) (hY : Bd Y W ps) (u : Nat) :
    Found.Pnp1502.pcTab xs k W ps u = Found.Pnp1502.pcTab xs' k W ps u := by
  show binV (rdL xs k (binV (rA ps (bitsW W u))) W []) = binV (rdL xs' k (binV (rA ps (bitsW W u))) W [])
  rw [rdA_agr xs xs' k Y hA W ps (bitsW W u) (Nat.le_of_eq (Found.Pnp1385.len_bitsW W u)) hY []]

theorem cof_agr (W : Nat) (ps : Nat -> List Bool) (j r e : Nat) (hY : Bd Y W (ps (2 * r + e))) :
    Cof xs k W W ps j r e = Cof xs' k W W ps j r e := by
  show Found.Pnp1466.decC (rdL xs k (binV (rA (ps (2 * r + e)) (bitsW W j))) W []) =
    Found.Pnp1466.decC (rdL xs' k (binV (rA (ps (2 * r + e)) (bitsW W j))) W [])
  rw [rdA_agr xs xs' k Y hA W _ (bitsW W j) (Nat.le_of_eq (Found.Pnp1385.len_bitsW W j)) hY []]

theorem tvF_agr (W : Nat) (Ps : Nat -> List Bool) (u r : Nat) (hY : Bd Y W (Ps r)) :
    Found.Pnp1479.tvF xs k W Ps u r = Found.Pnp1479.tvF xs' k W Ps u r := by
  show Found.Pnp1338.decC (ownO xs k W (Ps r) (bitsW W u)) = Found.Pnp1338.decC (ownO xs' k W (Ps r) (bitsW W u))
  rw [ownO_agr xs xs' k Y hA W (Ps r) (bitsW W u) (Nat.le_of_eq (Found.Pnp1385.len_bitsW W u)) hY]

end

theorem gLL_congrB (f g : Nat -> List (Option Bool)) : forall k, (forall r, r < k -> f r = g r) ->
    Found.Pnp743.gLL f k = Found.Pnp743.gLL g k
  | 0, _ => rfl
  | k + 1, h => by
    show Found.Pnp743.gLL f k ++ [f k] = Found.Pnp743.gLL g k ++ [g k]
    rw [gLL_congrB f g k (fun r hr => h r (Nat.lt_succ_of_lt hr)), h k (Nat.lt_succ_self k)]

section
variable (xs xs' : List (List Bool)) (k Y : Nat) (hA : AgB xs xs' k Y)
include hA

theorem tv_agr (W K : Nat) (Ps : Nat -> List Bool) (ps : List Bool) (sk : Nat -> List (Prod Nat Nat))
    (hP : forall r, r < K -> Bd Y W (Ps r)) (hY : Bd Y W ps) (u : Nat) :
    Found.Pnp1479.tv xs k W K Ps (Found.Pnp1502.pcTab xs k W ps) sk u =
      Found.Pnp1479.tv xs' k W K Ps (Found.Pnp1502.pcTab xs' k W ps) sk u := by
  show ((Found.Pnp1502.pcTab xs k W ps u, Found.Pnp743.gLL (Found.Pnp1479.tvF xs k W Ps u) K), sk u) =
    ((Found.Pnp1502.pcTab xs' k W ps u, Found.Pnp743.gLL (Found.Pnp1479.tvF xs' k W Ps u) K), sk u)
  rw [pcTab_agr xs xs' k Y hA W ps hY u,
    gLL_congrB _ _ K (fun r hr => tvF_agr xs xs' k Y hA W Ps u r (hP r hr))]

theorem okRC_agr (W : Nat) (psC0 psC1 ps jv : List Bool) (hj : jv.length <= W)
    (h0 : Bd Y W psC0) (h1 : Bd Y W psC1) (hY : Bd Y W ps) :
    okRC xs k W psC0 psC1 ps jv = okRC xs' k W psC0 psC1 ps jv := by
  unfold okRC
  rw [rdA_agr xs xs' k Y hA W psC0 jv hj h0 [], rdA_agr xs xs' k Y hA W psC1 jv hj h1 [],
    lstC_agr xs xs' k Y hA W psC0 ps jv hj h0 hY, lstC_agr xs xs' k Y hA W psC1 ps jv hj h1 hY]

theorem tabS_agr (W : Nat) (psC ps jv : List Bool) (hj : jv.length <= W) (hC : Bd Y W psC) (hY : Bd Y W ps)
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b sz : Nat) (c : Cfg) (r w n kv : Nat)
    (h : Found.Pnp1807.TabS xs k W psC ps jv mw xw p b sz c r w n kv) :
    Found.Pnp1807.TabS xs' k W psC ps jv mw xw p b sz c r w n kv := by
  unfold Found.Pnp1807.TabS at h ⊢
  rw [rdA_agr xs xs' k Y hA W psC jv hj hC [], lstC_agr xs xs' k Y hA W psC ps jv hj hC hY,
    ownO_agr xs xs' k Y hA W ps jv hj hY] at h
  exact h

theorem tabH_agr (W K : Nat) (psC Ps : Nat -> List Bool) (jv : List Bool) (hj : jv.length <= W)
    (hC : forall r, r < K -> Bd Y W (psC r)) (hP : forall r, r < K -> Bd Y W (Ps r))
    (mw : Nat) (xw : List (List Bool)) (p : List IIns) (b s : Nat) (c : Cfg) (w : Nat)
    (h : Found.Pnp1812.TabH xs k W K psC Ps jv mw xw p b s c w) :
    Found.Pnp1812.TabH xs' k W K psC Ps jv mw xw p b s c w := by
  intro r hr
  obtain ⟨n, hn⟩ := h r hr
  exact ⟨n, tabS_agr xs xs' k Y hA W (psC r) (Ps r) jv hj (hC r hr) (hP r hr) mw xw p b (pw 2 s) c r w n _ hn⟩

end

end Found.Pnp1880

#print axioms Found.Pnp1880.rb_agr
#print axioms Found.Pnp1880.rdL_agr
#print axioms Found.Pnp1880.rdA_agr
#print axioms Found.Pnp1880.ownO_agr
#print axioms Found.Pnp1880.lstC_agr
#print axioms Found.Pnp1880.pcTab_agr
#print axioms Found.Pnp1880.cof_agr
#print axioms Found.Pnp1880.tvF_agr
#print axioms Found.Pnp1880.gLL_congrB
#print axioms Found.Pnp1880.tv_agr
#print axioms Found.Pnp1880.okRC_agr
#print axioms Found.Pnp1880.tabS_agr
#print axioms Found.Pnp1880.tabH_agr
