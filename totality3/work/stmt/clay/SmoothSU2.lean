/-
  stmt/clay/SmoothSU2 — T45C-b3: SU(2) is smooth in the sense of stmt/clay/GaugeGrp: for X in the Lie algebra T,
  every t^k coefficient of f(exp_k(tX)) vanishes for every equation f of SU(2) (smooth_su2).
  The t^k coefficient (k ≥ 1) of a degree-2 equation is (QuadCoef, Cv2)
      sum_{a+b=k} [B(I,I) P_a P_b + B(I,X) P_a Q_b + B(X,I) Q_a P_b + B(X,X) Q_a Q_b] / (a! b!)
  with X^a = P_a I + Q_a X (PowSU2); B(I,X) + B(X,I) = 0 and B(X,X) = delta B(I,I) (BilSU2), and the two sums
  sum (P_a P_b + delta Q_a Q_b)/(a!b!) = P_k sum (-1)^a/(a!b!) and sum (P_a Q_b - Q_a P_b)/(a!b!) = Q_k sum (-1)^a/(a!b!)
  vanish (PQId, AltFact).  k = 0: f(I) = 0.  Lean 4 core only, no axioms.
-/
import stmt.clay.BilSU2
import stmt.clay.QuadCoef
import stmt.clay.Cv2
import stmt.clay.ExpCoef
import stmt.clay.PQId

namespace Open.YangMillsC.SmoothSU2

open LibRat Open.YangMills Open.YangMillsC Open.YangMillsC.Lem Open.YangMillsC.CoefT Open.YangMillsC.TanSU2
  Open.YangMillsC.PowSU2 Open.YangMillsC.BilSU2 Open.YangMillsC.QuadCoef Open.YangMillsC.Cv2
  Open.YangMillsC.ExpCoef Open.YangMillsC.AltFact Open.YangMillsC.PQId LibRing

/-! ## coefficients of the entries of exp_k(tX) -/

/-- the value at variable v of X^a = P_a I + Q_a X -/
def ev (X : LM) (a v : Nat) : Q := ratR.add (ratR.mul (pq X a).1 (idv v)) (ratR.mul (pq X a).2 (xv X v))

def sK (X : LM) (k : Nat) : Nat → MP := sMat 2 (expT 2 X k)

theorem cond_eq (b : Bool) (x y : Q) (h : x = y) : cond b x zeroQ = cond b y zeroQ := by rw [h]

theorem csv_re (X : LM) (e : Ent X) (k a i j : Nat) (hi : i < 2) (hj : j < 2) :
    coefT a (expT 2 X k i j).1 = cond (Nat.ble a k)
      (ratR.mul (ratR.add (ratR.mul (pq X a).1 (ci i j)) (ratR.mul (pq X a).2 (X i j).1)) (vF a)) zeroQ := by
  rw [coef_expT_re, (pow_form X e a i j hi hj).1]
  all_goals rfl

theorem csv_im (X : LM) (e : Ent X) (k a i j : Nat) (hi : i < 2) (hj : j < 2) :
    coefT a (expT 2 X k i j).2 = cond (Nat.ble a k) (ratR.mul (ratR.mul (pq X a).2 (X i j).2) (vF a)) zeroQ := by
  rw [coef_expT_im, (pow_form X e a i j hi hj).2]
  all_goals rfl

theorem im_ev (X : LM) (a v : Nat) (x : Q) (h0 : idv v = ratR.zero) (hx : xv X v = x) :
    ratR.mul (ratR.mul (pq X a).2 x) (vF a) = ratR.mul (ev X a v) (vF a) := by
  show _ = ratR.mul (ratR.add (ratR.mul (pq X a).1 (idv v)) (ratR.mul (pq X a).2 (xv X v))) (vF a)
  rw [h0, hx]; lib_ring

/-- **the coefficient of t^a in the entry of exp_k(tX) for variable v < 8** -/
theorem csv (X : LM) (e : Ent X) (k a v : Nat) (hv : Nat.blt v 8 = true) :
    cs (sK X k v) a = cond (Nat.ble a k) (ratR.mul (ev X a v) (vF a)) zeroQ := by
  cases v with
  | zero => exact csv_re X e k a 0 0 l0 l0
  | succ v =>
  cases v with
  | zero => exact (csv_im X e k a 0 0 l0 l0).trans (cond_eq _ _ _ (im_ev X a 1 _ rfl rfl))
  | succ v =>
  cases v with
  | zero => exact csv_re X e k a 0 1 l0 l1
  | succ v =>
  cases v with
  | zero => exact (csv_im X e k a 0 1 l0 l1).trans (cond_eq _ _ _ (im_ev X a 3 _ rfl rfl))
  | succ v =>
  cases v with
  | zero => exact csv_re X e k a 1 0 l1 l0
  | succ v =>
  cases v with
  | zero => exact (csv_im X e k a 1 0 l1 l0).trans (cond_eq _ _ _ (im_ev X a 5 _ rfl rfl))
  | succ v =>
  cases v with
  | zero => exact csv_re X e k a 1 1 l1 l1
  | succ v =>
  cases v with
  | zero => exact (csv_im X e k a 1 1 l1 l1).trans (cond_eq _ _ _ (im_ev X a 7 _ rfl rfl))
  | succ v => exact Bool.noConfusion (show false = true from hv)

/-! ## Nat helpers (no core lemmas) -/

theorem ble_refl : ∀ n : Nat, Nat.ble n n = true
  | 0 => rfl
  | n + 1 => ble_refl n

theorem ble_succ : ∀ x y : Nat, Nat.ble x y = true → Nat.ble x (y + 1) = true
  | 0, _, _ => rfl
  | _ + 1, 0, h => Bool.noConfusion h
  | x + 1, y + 1, h => ble_succ x y h

theorem ble_left (b : Nat) : ∀ a, Nat.ble a (a + b) = true
  | 0 => rfl
  | a + 1 => by rw [add_rc a b]; exact ble_left b a

theorem ble_right (b : Nat) : ∀ a, Nat.ble b (a + b) = true
  | 0 => by rw [Nat.zero_add]; exact ble_refl b
  | a + 1 => by rw [add_rc a b]; exact ble_succ b (a + b) (ble_right b a)

/-! ## the four pair sums -/

def S (X : LM) (m : Nat) (g h : Nat → Q × Q → Q) : Q :=
  cv2 (fun a b => ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (g a (pq X a)) (h b (pq X b)))) m 0

def fP : Nat → Q × Q → Q := fun _ p => p.1
def fQ : Nat → Q × Q → Q := fun _ p => p.2

/-- one quadratic term: cv of the coefficient sequences of variables v, w < 8 at t^m (m = k) -/
theorem cv_term (X : LM) (e : Ent X) (m v w : Nat) (hv : Nat.blt v 8 = true) (hw : Nat.blt w 8 = true) :
    cv (cs (sK X m v)) (cs (sK X m w)) m 0 =
      ratR.add (ratR.add (ratR.mul (ratR.mul (idv v) (idv w)) (S X m fP fP))
        (ratR.mul (ratR.mul (idv v) (xv X w)) (S X m fP fQ)))
      (ratR.add (ratR.mul (ratR.mul (xv X v) (idv w)) (S X m fQ fP))
        (ratR.mul (ratR.mul (xv X v) (xv X w)) (S X m fQ fQ))) := by
  rw [cv_eq]
  have hc : cv2 (fun a b => ratR.mul (cs (sK X m v) a) (cs (sK X m w) b)) m 0 =
      cv2 (fun a b => ratR.add (ratR.add
        (ratR.mul (ratR.mul (idv v) (idv w)) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).1 (pq X b).1)))
        (ratR.mul (ratR.mul (idv v) (xv X w)) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).1 (pq X b).2))))
        (ratR.add
        (ratR.mul (ratR.mul (xv X v) (idv w)) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).2 (pq X b).1)))
        (ratR.mul (ratR.mul (xv X v) (xv X w)) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).2 (pq X b).2)))))
        m 0 := by
    apply cv2_congr
    intro a b hab
    show ratR.mul (cs (sK X m v) a) (cs (sK X m w) b) = _
    have ha : Nat.ble a m = true := by rw [← show a + b = m from hab]; exact ble_left b a
    have hb : Nat.ble b m = true := by rw [← show a + b = m from hab]; exact ble_right b a
    rw [csv X e m a v hv, csv X e m b w hw, ha, hb]
    show ratR.mul (ratR.mul (ev X a v) (vF a)) (ratR.mul (ev X b w) (vF b)) = _
    unfold ev; lib_ring
  rw [hc, cv2_add, cv2_add, cv2_add, cv2_smul, cv2_smul, cv2_smul, cv2_smul]
  rfl

/-! ## the scalar sums vanish -/

theorem S_ppqq (X : LM) (n : Nat) :
    ratR.add (S X (n + 1) fP fP) (ratR.mul (dl X) (S X (n + 1) fQ fQ)) = ratR.zero := by
  unfold S
  rw [← cv2_smul, ← cv2_add]
  have hc : cv2 (fun a b => ratR.add (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fP a (pq X a)) (fP b (pq X b))))
      (ratR.mul (dl X) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fQ a (pq X a)) (fQ b (pq X b)))))) (n + 1) 0 =
      cv2 (fun a b => ratR.mul (pq X (n + 1)).1 (ratR.mul (uF a) (vF b))) (n + 1) 0 := by
    apply cv2_congr
    intro a b hab
    have h := (pq_ids X a b).1
    rw [show a + b = n + 1 from hab] at h
    show ratR.add (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).1 (pq X b).1))
      (ratR.mul (dl X) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).2 (pq X b).2))) =
      ratR.mul (pq X (n + 1)).1 (ratR.mul (ratR.mul (sgn a) (vF a)) (vF b))
    calc _ = ratR.mul (ratR.mul (vF a) (vF b))
          (ratR.add (ratR.mul (pq X a).1 (pq X b).1) (ratR.mul (dl X) (ratR.mul (pq X a).2 (pq X b).2))) := by lib_ring
      _ = ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (sgn a) (pq X (n + 1)).1) := by rw [h]
      _ = _ := by lib_ring
  rw [hc, cv2_smul, ← cv_eq, alt_zero]
  show ratR.mul (pq X (n + 1)).1 ratR.zero = ratR.zero; lib_ring

theorem S_pq_qp (X : LM) (n : Nat) : S X (n + 1) fQ fP = S X (n + 1) fP fQ := by
  have hz : ratR.add (S X (n + 1) fP fQ) (ratR.neg (S X (n + 1) fQ fP)) = ratR.zero := by
    unfold S
    have e1 : ratR.neg (cv2 (fun a b => ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fQ a (pq X a)) (fP b (pq X b))))
        (n + 1) 0) = cv2 (fun a b => ratR.mul (ratR.neg ratR.one)
          (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fQ a (pq X a)) (fP b (pq X b))))) (n + 1) 0 := by
      rw [cv2_smul]; lib_ring
    rw [e1, ← cv2_add]
    have hc : cv2 (fun a b => ratR.add (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fP a (pq X a)) (fQ b (pq X b))))
        (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (fQ a (pq X a)) (fP b (pq X b))))))
        (n + 1) 0 = cv2 (fun a b => ratR.mul (pq X (n + 1)).2 (ratR.mul (uF a) (vF b))) (n + 1) 0 := by
      apply cv2_congr
      intro a b hab
      have h := (pq_ids X a b).2
      rw [show a + b = n + 1 from hab] at h
      show ratR.add (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).1 (pq X b).2))
        (ratR.mul (ratR.neg ratR.one) (ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (pq X a).2 (pq X b).1))) =
        ratR.mul (pq X (n + 1)).2 (ratR.mul (ratR.mul (sgn a) (vF a)) (vF b))
      calc _ = ratR.mul (ratR.mul (vF a) (vF b))
            (ratR.add (ratR.mul (pq X a).1 (pq X b).2) (ratR.neg (ratR.mul (pq X a).2 (pq X b).1))) := by lib_ring
        _ = ratR.mul (ratR.mul (vF a) (vF b)) (ratR.mul (sgn a) (pq X (n + 1)).2) := by rw [h]
        _ = _ := by lib_ring
    rw [hc, cv2_smul, ← cv_eq, alt_zero]
    show ratR.mul (pq X (n + 1)).2 ratR.zero = ratR.zero; lib_ring
  calc S X (n + 1) fQ fP = ratR.add (S X (n + 1) fQ fP)
        (ratR.add (S X (n + 1) fP fQ) (ratR.neg (S X (n + 1) fQ fP))) := by rw [hz]; lib_ring
    _ = S X (n + 1) fP fQ := by lib_ring

/-! ## the quadratic sum of an equation -/

theorem qsum_bil (X : LM) (e : Ent X) (m : Nat) : ∀ f, AllBelow 8 f →
    qsum (sK X m) m f =
      ratR.add (ratR.add (ratR.mul (bil idv idv f) (S X m fP fP)) (ratR.mul (bil idv (xv X) f) (S X m fP fQ)))
        (ratR.add (ratR.mul (bil (xv X) idv f) (S X m fQ fP)) (ratR.mul (bil (xv X) (xv X) f) (S X m fQ fQ)))
  | [], _ => by
    show ratR.zero = ratR.add (ratR.add (ratR.mul ratR.zero (S X m fP fP)) (ratR.mul ratR.zero (S X m fP fQ)))
      (ratR.add (ratR.mul ratR.zero (S X m fQ fP)) (ratR.mul ratR.zero (S X m fQ fQ)))
    lib_ring
  | (c, mm) :: r, h => by
    have hr := qsum_bil X e m r (fun t ht => h t (List.Mem.tail _ ht))
    have hm : Below 8 mm := h (c, mm) (List.Mem.head _)
    show ratR.add (contrib (sK X m) m c mm) (qsum (sK X m) m r) = _
    rw [hr]
    show _ = ratR.add (ratR.add (ratR.mul (ratR.add (bterm idv idv c mm) (bil idv idv r)) _)
      (ratR.mul (ratR.add (bterm idv (xv X) c mm) (bil idv (xv X) r)) _))
      (ratR.add (ratR.mul (ratR.add (bterm (xv X) idv c mm) (bil (xv X) idv r)) _)
      (ratR.mul (ratR.add (bterm (xv X) (xv X) c mm) (bil (xv X) (xv X) r)) _))
    cases mm with
    | nil =>
      show ratR.add ratR.zero _ = ratR.add (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
        (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
      lib_ring
    | cons v mm =>
      cases mm with
      | nil =>
        show ratR.add ratR.zero _ = ratR.add (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
          (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
        lib_ring
      | cons w mm =>
        cases mm with
        | nil =>
          show ratR.add (ratR.mul c (cv (cs (sK X m v)) (cs (sK X m w)) m 0)) _ = _
          rw [cv_term X e m v w (hm v (List.Mem.head _)) (hm w (List.Mem.tail _ (List.Mem.head _)))]
          show _ = ratR.add (ratR.add
            (ratR.mul (ratR.add (ratR.mul c (ratR.mul (idv v) (idv w))) (bil idv idv r)) (S X m fP fP))
            (ratR.mul (ratR.add (ratR.mul c (ratR.mul (idv v) (xv X w))) (bil idv (xv X) r)) (S X m fP fQ)))
            (ratR.add
            (ratR.mul (ratR.add (ratR.mul c (ratR.mul (xv X v) (idv w))) (bil (xv X) idv r)) (S X m fQ fP))
            (ratR.mul (ratR.add (ratR.mul c (ratR.mul (xv X v) (xv X w))) (bil (xv X) (xv X) r)) (S X m fQ fQ)))
          lib_ring
        | cons u mm =>
          show ratR.add ratR.zero _ = ratR.add (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
            (ratR.add (ratR.mul (ratR.add ratR.zero _) _) (ratR.mul (ratR.add ratR.zero _) _))
          lib_ring

/-! ## one equation -/

theorem evP_congrB (ρ1 ρ2 : Nat → Q) (h : ∀ v, Nat.blt v 8 = true → ρ1 v = ρ2 v) :
    ∀ p, AllBelow 8 p → evP ρ1 p = evP ρ2 p
  | [], _ => rfl
  | (c, m) :: r, hp => by
    have hm : ∀ m' : List Nat, Below 8 m' → evMono ρ1 m' = evMono ρ2 m' := by
      intro m'
      induction m' with
      | nil => intro _; rfl
      | cons v m' ih =>
        intro hb
        show ratR.mul (ρ1 v) (evMono ρ1 m') = ratR.mul (ρ2 v) (evMono ρ2 m')
        rw [h v (hb v (List.Mem.head _)), ih (fun w hw => hb w (List.Mem.tail _ hw))]
    show ratR.add (ratR.mul c (evMono ρ1 m)) (evP ρ1 r) = ratR.add (ratR.mul c (evMono ρ2 m)) (evP ρ2 r)
    rw [hm m (hp (c, m) (List.Mem.head _)), evP_congrB ρ1 ρ2 h r (fun t ht => hp t (List.Mem.tail _ ht))]

/-- **one equation**: from its kernel checks, every coefficient vanishes -/
theorem smooth_f (X : LM) (e : Ent X) (f : MP) (t : Q) (hf : allBelowB 8 f = true) (hq : quadB f = true)
    (hB : Norm.check (subst sXX (bilP f)) (mpScale t [] dP) = true)
    (hA : Norm.check (mpAdd (subst sIX (bilP f)) (subst sXI (bilP f))) [] = true)
    (hI : bil idv idv f = t) (h0 : evP idv f = zeroQ) :
    ∀ k, coefT k (atM 2 (expT 2 X k) f) = zeroQ
  | 0 => by
    show coefT 0 (subst (sK X 0) f) = zeroQ
    rw [c0_subst]
    rw [evP_congrB (c0 (sK X 0)) idv (fun v hv => by
      show cs (sK X 0 v) 0 = idv v
      rw [csv X e 0 0 v hv]
      show ratR.mul (ratR.add (ratR.mul ratR.one (idv v)) (ratR.mul ratR.zero (xv X v))) (vF 0) = idv v
      rw [vF_zero]; lib_ring) f (allBelowB_ok 8 f hf)]
    exact h0
  | n + 1 => by
    have hb := allBelowB_ok 8 f hf
    have ⟨hXX, hIX⟩ := bil_facts X e f t hf hB hA
    show coefT (n + 1) (subst (sK X (n + 1)) f) = zeroQ
    rw [quad_coef _ n f hq, qsum_bil X e (n + 1) f hb, hXX, hI, S_pq_qp X n]
    have z := S_ppqq X n
    calc _ = ratR.add (ratR.mul t (ratR.add (S X (n + 1) fP fP) (ratR.mul (dl X) (S X (n + 1) fQ fQ))))
          (ratR.mul (ratR.add (bil idv (xv X) f) (bil (xv X) idv f)) (S X (n + 1) fP fQ)) := by lib_ring
      _ = ratR.add (ratR.mul t ratR.zero) (ratR.mul ratR.zero (S X (n + 1) fP fQ)) := by rw [z, hIX]
      _ = ratR.zero := by lib_ring

def nthQ : List Q → Nat → Q
  | [], _ => zeroQ
  | x :: _, 0 => x
  | _ :: l, m + 1 => nthQ l m

/-- the B(I, I) values of the ten equations -/
def TB : List Q := [oneQ, zeroQ, zeroQ, zeroQ, zeroQ, zeroQ, oneQ, zeroQ, oneQ, zeroQ]

theorem smooth_k (X : LM) (e : Ent X) (k : Nat) (_hk : Nat.blt k 10 = true)
    (h1 : allBelowB 8 (nthL SU2.all k) = true) (h2 : quadB (nthL SU2.all k) = true)
    (h3 : Norm.check (subst sXX (bilP (nthL SU2.all k))) (mpScale (nthQ TB k) [] dP) = true)
    (h4 : Norm.check (mpAdd (subst sIX (bilP (nthL SU2.all k))) (subst sXI (bilP (nthL SU2.all k)))) [] = true)
    (h5 : bil idv idv (nthL SU2.all k) = nthQ TB k) (h6 : evP idv (nthL SU2.all k) = zeroQ) :
    ∀ n, coefT n (atM 2 (expT 2 X n) (nthL SU2.all k)) = zeroQ :=
  smooth_f X e _ _ h1 h2 h3 h4 h5 h6

end Open.YangMillsC.SmoothSU2

#print axioms Open.YangMillsC.SmoothSU2.cond_eq
#print axioms Open.YangMillsC.SmoothSU2.csv_re
#print axioms Open.YangMillsC.SmoothSU2.csv_im
#print axioms Open.YangMillsC.SmoothSU2.im_ev
#print axioms Open.YangMillsC.SmoothSU2.csv
#print axioms Open.YangMillsC.SmoothSU2.ble_refl
#print axioms Open.YangMillsC.SmoothSU2.ble_succ
#print axioms Open.YangMillsC.SmoothSU2.ble_left
#print axioms Open.YangMillsC.SmoothSU2.ble_right
#print axioms Open.YangMillsC.SmoothSU2.cv_term
#print axioms Open.YangMillsC.SmoothSU2.S_ppqq
#print axioms Open.YangMillsC.SmoothSU2.S_pq_qp
#print axioms Open.YangMillsC.SmoothSU2.qsum_bil
#print axioms Open.YangMillsC.SmoothSU2.evP_congrB
#print axioms Open.YangMillsC.SmoothSU2.smooth_f
#print axioms Open.YangMillsC.SmoothSU2.smooth_k
