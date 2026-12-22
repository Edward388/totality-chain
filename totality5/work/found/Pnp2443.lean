/-
  T330 piece 2443. found/Pnp2443 -- S5 from the KRW step for the table compositions (item (iv), step (d)).

  The language is LF2 of Pnp2442, which is in P_RM and hence in NP_RM. If LF2 had ACC0 formulas of code length pe e n,
  fixing the header unC t ++ unC k ++ tab gives an ACC0 formula G for the k-layer table composition with
  lvA G <= 3 pe e n, n = |header| + t^k (restr1). Its embedding is an oracle formula with the same leaves
  (LibAccMagLocal.ev_emb, LibAccMagMMW.lv_emb). Under the KRW step with A >= t^m every such formula has at least
  (t^k)^m X0 leaves (LibAccKrwCond.krw_lb_poly). Taking m one above the degree of a polynomial bound
  pe e n <= (n + bnd e)^(deg e) (pe_poly) and k = 3 (c + 2)^(deg e) with c the k-free part of n + bnd e, the two bounds
  contradict (k < t^k for t >= 2). So the KRW hypothesis kh (one oracle O, for every m a table of some width t >= 2 with
  |tab| = 2^t, a lower bound X0 >= 1 for one table and the step factor A >= t^m) gives S5 (s5_of_krw).
    * lv_eq/lvL_eq, restr1, pw_eq, pw_mul, pw_one, lt_pw, deg, bnd, pe_poly, ar6, ar7, ar8, KH, s5_of_krw.
  CIC dependence: none.
-/
import found.Pnp2442
import found.Pnp262
import found.Pnp101
import lib.acc.AccKrwCond
import lib.acc.AccMagMMW
import lib.Semi

namespace Found.Pnp2443

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp191 (asg)
open Found.Pnp238 (unC)
open Found.Pnp815 (AF AFL evA)
open Found.Pnp2435 (Fam tabF)
open Found.Pnp2442 (LF2 lf2_val lf2_inP)
open LibAccKrwIter (pw)

mutual
theorem lv_eq : forall f : AF, LibAccRestrict.lvA f = LibAccCompose.lvA f
  | .var _ => rfl
  | .neg f => lv_eq f
  | .andG l => lvL_eq l
  | .orG l => lvL_eq l
  | .modG _ l => lvL_eq l
theorem lvL_eq : forall l : AFL, LibAccRestrict.lvL l = LibAccCompose.lvL l
  | .nil => rfl
  | .cons f l => by
    show LibAccRestrict.lvA f + LibAccRestrict.lvL l = LibAccCompose.lvA f + LibAccCompose.lvL l
    rw [lv_eq f, lvL_eq l]
end

/-- The restriction for one formula of the right input length. -/
theorem restr1 (f : AF) (t k : Nat) (tab : List Bool) (h1 : 1 <= t) (ht : tab.length = 2 ^ t)
    (hv : forall y : List Bool, y.length = (unC t ++ (unC k ++ tab)).length + t ^ k -> evA (asg y) f = LF2 y) :
    Exists fun G : AF => LibAccRestrict.lvA G <= 3 * (Found.Pnp821.encA f []).length /\
      forall x, evA x G = Fam (tabF tab) t k x := by
  let hdr := unC t ++ (unC k ++ tab)
  refine ⟨LibAccCompose.substA (Found.Pnp2436.sig hdr (t ^ k)) f, ?_, fun x => ?_⟩
  · refine Nat.le_trans (Found.Pnp2436.lv_sub _ (Found.Pnp2436.lv_sig hdr (t ^ k)) f) ?_
    refine Nat.le_trans ?_ (Found.Pnp2379.sz_lv_fan_enc f)
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)
  · rw [LibAccCompose.ev_sub]
    rw [LibAccCompose.ev_congr _ (asg (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)))
      (fun i => Found.Pnp2436.sig_val hdr (t ^ k) x i) f]
    have hl : (hdr ++ Found.Pnp2436.xsF x 0 (t ^ k)).length = hdr.length + t ^ k := by
      rw [Found.Pnp2398.len_appG, Found.Pnp2436.xsF_len]
    rw [hv _ hl]
    have e1 : hdr ++ Found.Pnp2436.xsF x 0 (t ^ k) =
        unC t ++ (unC k ++ (tab ++ Found.Pnp2436.xsF x 0 (t ^ k))) := by
      show (unC t ++ (unC k ++ tab)) ++ Found.Pnp2436.xsF x 0 (t ^ k) = _
      rw [Found.Pnp2436.bassoc, Found.Pnp2436.bassoc]
    rw [e1, lf2_val t k tab _ h1 ht (Found.Pnp2436.xsF_len x 0 (t ^ k))]
    refine Found.Pnp2435.fam_congr _ t k _ _ (fun i hi => ?_)
    rw [Found.Pnp2436.xsF_asg x 0 (t ^ k) i hi, Nat.zero_add]

/-! Powers. -/

theorem pw_eq (a : Nat) : forall k : Nat, pw a k = a ^ k
  | 0 => rfl
  | k + 1 => by
    show pw a k * a = a ^ k * a
    rw [pw_eq a k]

theorem pw_mul (a b : Nat) : forall k : Nat, pw (a * b) k = pw a k * pw b k
  | 0 => rfl
  | k + 1 => by
    show pw (a * b) k * (a * b) = (pw a k * a) * (pw b k * b)
    rw [pw_mul a b k]
    generalize pw a k = p
    generalize pw b k = q
    lib_nat

theorem pw_one (a : Nat) (ha : 1 <= a) : forall k : Nat, 1 <= pw a k
  | 0 => Nat.le_refl 1
  | k + 1 => Nat.le_trans (Nat.le_of_eq (Nat.mul_one 1).symm) (Nat.mul_le_mul (pw_one a ha k) ha)

theorem lt_pw (t : Nat) (ht : 2 <= t) : forall k : Nat, k < pw t k
  | 0 => Nat.le_refl 1
  | k + 1 => by
    have ih := lt_pw t ht k
    show k + 1 < pw t k * t
    have e : pw t k * 2 = pw t k + pw t k := by lib_nat
    refine Nat.lt_of_lt_of_le ?_ (Nat.mul_le_mul_left (pw t k) ht)
    rw [e]
    exact Nat.add_lt_add_of_lt_of_le ih (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le k)) ih)

theorem pw_add (a : Nat) (i : Nat) : forall j : Nat, pw a (i + j) = pw a i * pw a j
  | 0 => (Nat.mul_one _).symm
  | j + 1 => by
    show pw a (i + j) * a = pw a i * (pw a j * a)
    rw [pw_add a i j]
    generalize pw a i = p
    generalize pw a j = q
    lib_nat

/-! A polynomial bound for PE. -/

def deg : PE -> Nat
  | .x => 1
  | .c _ => 1
  | .add a b => deg a + deg b + 1
  | .mul a b => deg a + deg b

def bnd : PE -> Nat
  | .x => 2
  | .c k => k + 2
  | .add a b => bnd a + bnd b
  | .mul a b => bnd a + bnd b

theorem bnd_two : forall e : PE, 2 <= bnd e
  | .x => Nat.le_refl 2
  | .c k => Nat.le_add_left 2 k
  | .add a _ => Nat.le_trans (bnd_two a) (Nat.le_add_right _ _)
  | .mul a _ => Nat.le_trans (bnd_two a) (Nat.le_add_right _ _)

theorem pw_mono_e (N : Nat) (hN : 1 <= N) (a : Nat) : forall b : Nat, pw N a <= pw N (a + b)
  | 0 => Nat.le_refl _
  | b + 1 => Nat.le_trans (pw_mono_e N hN a b)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hN))

theorem pe_poly : forall (e : PE) (n : Nat), pe e n <= pw (n + bnd e) (deg e)
  | .x, n => by
    show n <= 1 * (n + 2)
    rw [Nat.one_mul]
    exact Nat.le_add_right n 2
  | .c k, n => by
    show k <= 1 * (n + (k + 2))
    rw [Nat.one_mul]
    exact Nat.le_trans (Nat.le_add_right k 2) (Nat.le_add_left _ n)
  | .add a b, n => by
    have ha := pe_poly a n
    have hb := pe_poly b n
    let N := n + (bnd a + bnd b)
    have h2 : 2 <= N := Nat.le_trans (Nat.le_trans (bnd_two a) (Nat.le_add_right _ _)) (Nat.le_add_left _ n)
    have h1 : 1 <= N := Nat.le_trans (Nat.le_succ 1) h2
    have ga : pw (n + bnd a) (deg a) <= pw N (deg a + deg b) :=
      Nat.le_trans (LibAccKrwIter.pw_le _ _ (Nat.add_le_add_left (Nat.le_add_right _ _) n) _) (pw_mono_e N h1 _ _)
    have gb : pw (n + bnd b) (deg b) <= pw N (deg a + deg b) := by
      refine Nat.le_trans (LibAccKrwIter.pw_le (n + bnd b) N (Nat.add_le_add_left (Nat.le_add_left (bnd b) (bnd a)) n) _) ?_
      rw [Nat.add_comm (deg a) (deg b)]
      exact pw_mono_e N h1 _ _
    show pe a n + pe b n <= pw N (deg a + deg b) * N
    refine Nat.le_trans (Nat.add_le_add (Nat.le_trans ha ga) (Nat.le_trans hb gb)) ?_
    have e : pw N (deg a + deg b) + pw N (deg a + deg b) = pw N (deg a + deg b) * 2 := by
      generalize pw N (deg a + deg b) = p
      lib_nat
    rw [e]
    exact Nat.mul_le_mul_left _ h2
  | .mul a b, n => by
    have ha := pe_poly a n
    have hb := pe_poly b n
    let N := n + (bnd a + bnd b)
    have h1 : 1 <= N := Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ 1) (bnd_two a)) (Nat.le_add_right _ _))
      (Nat.le_add_left _ n)
    have ga : pw (n + bnd a) (deg a) <= pw N (deg a) :=
      LibAccKrwIter.pw_le _ _ (Nat.add_le_add_left (Nat.le_add_right _ _) n) _
    have gb : pw (n + bnd b) (deg b) <= pw N (deg b) :=
      LibAccKrwIter.pw_le (n + bnd b) N (Nat.add_le_add_left (Nat.le_add_left (bnd b) (bnd a)) n) _
    show pe a n * pe b n <= pw N (deg a + deg b)
    rw [pw_add N (deg a) (deg b)]
    exact Nat.mul_le_mul (Nat.le_trans ha ga) (Nat.le_trans hb gb)

theorem len_unC (r : Nat) : (unC r).length = r + 1 := by
  show (Found.Pnp23.tr r ++ [false]).length = r + 1
  rw [Found.Pnp2398.len_appG, Found.Owf147.tr_len]
  rfl

theorem ar6 (t k T2 P B : Nat) : t + 1 + (k + 1 + T2) + P + B = (t + 1 + 1 + T2 + B) + k + P := by lib_nat

theorem ar7 (c k P : Nat) (hk : k < P) (hP : 1 <= P) : c + k + P <= (c + 2) * P := by
  have e : (c + 2) * P = c * P + P + P := by lib_nat
  rw [e]
  have hc : c <= c * P := Nat.le_trans (Nat.le_of_eq (Nat.mul_one c).symm) (Nat.mul_le_mul_left c hP)
  exact Nat.add_le_add_right (Nat.add_le_add hc (Nat.le_of_lt hk)) P

theorem ar8 (Q R K P : Nat) (e : K = 3 * R) (h : Q * P <= 3 * (R * Q)) : P * Q <= K * Q := by
  rw [e, Nat.mul_comm P Q]
  have e2 : 3 * (R * Q) = 3 * R * Q := by lib_nat
  rw [<- e2]
  exact h

/-- The KRW hypothesis for the table compositions: one oracle O; for every m a table width t >= 2 and a table of
  length 2^t whose compositions have a starting lower bound X0 >= 1 and the KRW step with factor A >= t^m. -/
def KH (O : List Bool -> Bool) : Prop :=
  forall m : Nat, Exists fun t : Nat => Exists fun tab : List Bool => Exists fun A : Nat => Exists fun X0 : Nat =>
    2 <= t /\ tab.length = 2 ^ t /\ 1 <= X0 /\ pw t m <= A /\
    LibAccKrwCond.KrwStep O (Fam (tabF tab) t) A /\ LibAccKrwCond.LB O (Fam (tabF tab) t 0) X0

/-- **S5 from the KRW step.** -/
theorem s5_of_krw (O : List Bool -> Bool) (h : KH O) : Found.Pnp2329.S5 := by
  refine ⟨LF2, Found.Pnp262.p_sub_np LF2 lf2_inP, fun hacc => ?_⟩
  obtain ⟨e, _, _, hh⟩ := hacc
  obtain ⟨t, tab, A, X0, ht2, htab, hX, hA, hK, h0⟩ := h (deg e + 1)
  let c := t + 1 + 1 + 2 ^ t + bnd e
  let K := 3 * pw (c + 2) (deg e)
  let P := pw t K
  have hP1 : 1 <= P := pw_one t (Nat.le_trans (Nat.le_succ 1) ht2) K
  have hkP : K < P := lt_pw t ht2 K
  let n := (unC t ++ (unC K ++ tab)).length + t ^ K
  obtain ⟨f, hl, _, _, hv⟩ := hh n
  obtain ⟨G, hG1, hG2⟩ := restr1 f t K tab (Nat.le_trans (Nat.le_succ 1) ht2) htab hv
  have hlb := LibAccKrwCond.krw_lb_poly O (Fam (tabF tab) t) t (deg e + 1) A X0 hA hK h0 K (LibAccMagLocal.emb G)
    (fun x => by rw [LibAccMagLocal.ev_emb]; exact hG2 x)
  rw [LibAccMagMMW.lv_emb, <- lv_eq] at hlb
  have hn : n + bnd e = c + K + P := by
    show (unC t ++ (unC K ++ tab)).length + t ^ K + bnd e = c + K + P
    rw [Found.Pnp2398.len_appG, Found.Pnp2398.len_appG, len_unC, len_unC, htab, <- pw_eq t K]
    exact ar6 t K (2 ^ t) P (bnd e)
  have hup : pw (n + bnd e) (deg e) <= pw (c + 2) (deg e) * pw P (deg e) := by
    rw [<- pw_mul, hn]
    exact LibAccKrwIter.pw_le _ _ (ar7 c K P hkP hP1) _
  have hchain : pw P (deg e) * P <= 3 * (pw (c + 2) (deg e) * pw P (deg e)) := by
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 hup)
    refine Nat.le_trans ?_ (Nat.mul_le_mul_left 3 (pe_poly e n))
    refine Nat.le_trans ?_ (Nat.le_trans hG1 (Nat.mul_le_mul_left 3 hl))
    refine Nat.le_trans ?_ hlb
    show pw P (deg e) * P <= pw P (deg e + 1) * X0
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one _).symm) (Nat.mul_le_mul_left _ hX)
  have hc := Found.Pnp101.cancel_r (pw_one P hP1 (deg e)) (ar8 (pw P (deg e)) (pw (c + 2) (deg e)) K P rfl hchain)
  exact absurd hc (Nat.not_le_of_gt hkP)

end Found.Pnp2443

#print axioms Found.Pnp2443.lv_eq
#print axioms Found.Pnp2443.lvL_eq
#print axioms Found.Pnp2443.restr1
#print axioms Found.Pnp2443.pw_eq
#print axioms Found.Pnp2443.pw_mul
#print axioms Found.Pnp2443.pw_one
#print axioms Found.Pnp2443.lt_pw
#print axioms Found.Pnp2443.pw_add
#print axioms Found.Pnp2443.bnd_two
#print axioms Found.Pnp2443.pw_mono_e
#print axioms Found.Pnp2443.pe_poly
#print axioms Found.Pnp2443.len_unC
#print axioms Found.Pnp2443.ar6
#print axioms Found.Pnp2443.ar7
#print axioms Found.Pnp2443.ar8
#print axioms Found.Pnp2443.s5_of_krw
