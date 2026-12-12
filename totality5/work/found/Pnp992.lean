/-
  T330 piece 992. found/Pnp992 -- the language KanZ at the third level (route (a)-3: Pnp920, Pnp980
  and Pnp983 again with the table map tabZ of Pnp989 in place of tabD; nothing in them used more
  of tabD than that it is a function of the description; so KanZ is in SigK 3 as soon as the
  concrete check V0c, now built from tabZ, is in P_RM).

  Q3B m L: the Boolean inner condition with tabZ m; q3B_iff: it is Q3G (tabZ m). kan_q3B: KanZ by
  Q3B. Pre3, q3B_free, q3B_dlen, pow2_pos: as in Pnp980; q3B_long now replaces a probe longer than
  L by any other probe longer than L (tabZ of the empty string need not differ from p), so the
  polynomial bound takes L + 3 for L + 2. splitE, V0c, V1c, V2c, kan_sig3:
  as in Pnp983 for KanZ.
    * Q3B, Pre3, splitE, V0c, V1c, V2c; q3B_iff, kan_q3B, q3B_free, q3B_dlen, pow2_pos, ble_false, q3B_long,
      splitE_enc, v0_enc, nn, sig_step, pre_imp, q3B_nopre, q3B_q, pre_nil, q3B_plen, pre_len,
      le_enc, v2_false, v1_iff, and_tt, kan_sig3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp989
import found.Pnp983

namespace Found.Pnp992

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp17 (eqL eqL_refl eqL_eq)
open Found.Pnp679 (rdW)
open Found.Pnp775 (idxB tkL)
open Found.Owf4 (InPrm)
open Found.Pnp914 (SigK)
open Found.Pnp920 (imp imp_true and_true' eqL_false eqL_true beq_iff ble_iff blt_iff)
open Found.Pnp977 (exB exB_iff)
open Found.Pnp986 (Q3G)
open Found.Pnp989 (tabZ KanZ kanZ_q3)

def Q3B (m L : Nat) (p q d' d : List Bool) : Bool :=
  Nat.beq p.length (pow2 m) &&
    (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p))
        (Nat.ble d.length L && eqL (tabZ m d) q)))

theorem q3B_iff (m L : Nat) (p q d' d : List Bool) : Q3B m L p q d' d = true <-> Q3G (tabZ m) m L p q d' d := by
  unfold Q3B Q3G
  refine (and_true' _ _).trans ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨h1, h23⟩ := h
    obtain ⟨h2, h3⟩ := (and_true' _ _).1 h23
    refine ⟨(beq_iff _ _).1 h1, fun hl he => ?_, fun hq hlt => ?_⟩
    · exact (eqL_false _ _).1 ((imp_true _ _).1 h2 ((ble_iff _ _).2 hl)) he
    · have := (imp_true _ _).1 ((imp_true _ _).1 h3 ((beq_iff _ _).2 hq)) ((blt_iff _ _).2 hlt)
      obtain ⟨a, b⟩ := (and_true' _ _).1 this
      exact ⟨(ble_iff _ _).1 a, (eqL_true _ _).1 b⟩
  · obtain ⟨h1, h2, h3⟩ := h
    refine ⟨(beq_iff _ _).2 h1, (and_true' _ _).2 ⟨(imp_true _ _).2 (fun hl => (eqL_false _ _).2
      (h2 ((ble_iff _ _).1 hl))), (imp_true _ _).2 (fun hq => (imp_true _ _).2 (fun hlt => ?_))⟩⟩
    obtain ⟨a, b⟩ := h3 ((beq_iff _ _).1 hq) ((blt_iff _ _).1 hlt)
    exact (and_true' _ _).2 ⟨(ble_iff _ _).2 a, (eqL_true _ _).2 b⟩

theorem kan_q3B (m Lf : Nat -> Nat) (x : List Bool)
    (h : pow2 (Lf x.length + 1) <= pow2 (pow2 (m x.length))) :
    KanZ m Lf x = true <-> Exists fun p : List Bool => (forall q d' : List Bool, Exists fun d : List Bool =>
      Q3B (m x.length) (Lf x.length) p q d' d = true) /\ rdW p (idxB (tkL (m x.length) x)) = true :=
  (kanZ_q3 m Lf x h).trans ⟨fun hh => match hh with
      | ⟨p, hq, hr⟩ => ⟨p, fun q d' => match hq q d' with
        | ⟨d, hd⟩ => ⟨d, (q3B_iff _ _ p q d' d).2 hd⟩, hr⟩,
    fun hh => match hh with
      | ⟨p, hq, hr⟩ => ⟨p, fun q d' => match hq q d' with
        | ⟨d, hd⟩ => ⟨d, (q3B_iff _ _ p q d' d).1 hd⟩, hr⟩⟩

def Pre3 (m : Nat) (p q : List Bool) : Bool := Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)

theorem q3B_free (m L : Nat) (p q d' d d0 : List Bool) (hp : Pre3 m p q = false) :
    Q3B m L p q d' d = Q3B m L p q d' d0 := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabZ m d) q)))) =
    (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d0.length L && eqL (tabZ m d0) q))))
  have hp' : (Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)) = false := hp
  cases e1 : Nat.beq q.length (pow2 m) with
  | false => rfl
  | true =>
    rw [e1] at hp'
    have e2 : Nat.blt (idxB q) (idxB p) = false := hp'
    rw [e2]; rfl

theorem q3B_dlen (m L : Nat) (p q d' d : List Bool) (h : Q3B m L p q d' d = true) (hp : Pre3 m p q = true) :
    d.length <= L := by
  have h' : (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabZ m d) q)))) = true := h
  have hp' : (Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)) = true := hp
  cases e1 : Nat.beq q.length (pow2 m) with
  | false => rw [e1] at hp'; exact Bool.noConfusion hp'
  | true =>
    rw [e1] at hp'
    have e2 : Nat.blt (idxB q) (idxB p) = true := hp'
    rw [e1, e2] at h'
    cases e3 : Nat.ble d.length L with
    | true => exact Nat.le_of_ble_eq_true e3
    | false =>
      rw [e3] at h'
      have z : forall a b : Bool, (a && (b && imp true (imp true (false && eqL (tabZ m d) q)))) = false :=
        fun a b => by cases a <;> cases b <;> rfl
      rw [z] at h'
      exact Bool.noConfusion h'

theorem pow2_pos : forall m : Nat, 0 < pow2 m
  | 0 => Nat.zero_lt_one
  | m + 1 => Nat.lt_of_lt_of_le (pow2_pos m) (Nat.le_add_right _ _)

theorem ble_false (a L : Nat) (h : L < a) : Nat.ble a L = false := by
  cases e : Nat.ble a L with
  | false => rfl
  | true => exact absurd (Nat.le_of_ble_eq_true e) (Nat.not_le_of_lt h)

theorem q3B_long (m L : Nat) (p q d' d'' d : List Bool) (hd : L < d'.length) (hd2 : L < d''.length) :
    Q3B m L p q d' d = Q3B m L p q d'' d := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) && _)) =
    (Nat.beq p.length (pow2 m) && (imp (Nat.ble d''.length L) (!(eqL (tabZ m d'') p)) && _))
  rw [ble_false _ _ hd, ble_false _ _ hd2]
  rfl

def splitE (z : List Bool) : List Bool × List Bool := (Found.Pnp261.fET z, Found.Pnp965.sET z)

theorem splitE_enc (w x : List Bool) : splitE (enc x w) = (x, w) := by
  show (Found.Pnp261.fET (enc x w), Found.Pnp965.sET (enc x w)) = (x, w)
  rw [Found.Pnp261.fET_enc, Found.Pnp965.sET_enc]

def V0c (m Lf : Nat -> Nat) (z : List Bool) : Bool :=
  !(Q3B (m (splitE (splitE (splitE z).1).1).1.length) (Lf (splitE (splitE (splitE z).1).1).1.length)
      (splitE (splitE (splitE z).1).1).2 (splitE (splitE (splitE z).1).2).1 (splitE (splitE (splitE z).1).2).2
      (splitE z).2 &&
    rdW (splitE (splitE (splitE z).1).1).2
      (idxB (tkL (m (splitE (splitE (splitE z).1).1).1.length) (splitE (splitE (splitE z).1).1).1)))

theorem v0_enc (m Lf : Nat -> Nat) (x p y d : List Bool) :
    V0c m Lf (enc (enc (enc x p) y) d) =
      !(Q3B (m x.length) (Lf x.length) p (splitE y).1 (splitE y).2 d && rdW p (idxB (tkL (m x.length) x))) := by
  have e1 := splitE_enc d (enc (enc x p) y)
  have e2 := splitE_enc y (enc x p)
  have e3 := splitE_enc p x
  unfold V0c
  rw [e1]
  show (!(Q3B (m (splitE (splitE (enc (enc x p) y)).1).1.length) (Lf (splitE (splitE (enc (enc x p) y)).1).1.length)
      (splitE (splitE (enc (enc x p) y)).1).2 (splitE (splitE (enc (enc x p) y)).2).1
      (splitE (splitE (enc (enc x p) y)).2).2 d &&
    rdW (splitE (splitE (enc (enc x p) y)).1).2
      (idxB (tkL (m (splitE (splitE (enc (enc x p) y)).1).1.length) (splitE (splitE (enc (enc x p) y)).1).1)))) = _
  rw [e2]
  show (!(Q3B (m (splitE (enc x p)).1.length) (Lf (splitE (enc x p)).1.length) (splitE (enc x p)).2
      (splitE y).1 (splitE y).2 d &&
    rdW (splitE (enc x p)).2 (idxB (tkL (m (splitE (enc x p)).1.length) (splitE (enc x p)).1)))) = _
  rw [e3]

def V1c (m Lf : Nat -> Nat) (b : PE) (z : List Bool) : Bool := exB (pe b z.length) (fun d => !V0c m Lf (enc z d))

def V2c (m Lf : Nat -> Nat) (b : PE) (z : List Bool) : Bool := exB (pe b z.length) (fun y => !V1c m Lf b (enc z y))

theorem nn (a : Bool) : (!!a) = a := by cases a <;> rfl

theorem sig_step (k : Nat) (V : List Bool -> Bool) (b : PE) (h : SigK k V) :
    SigK (k + 1) (fun z => exB (pe b z.length) (fun y => !V (enc z y))) :=
  ⟨V, b, h, fun x => exB_iff (pe b x.length) (fun y => !V (enc x y))⟩

theorem pre_imp (m : Nat) (p q : List Bool) (X : Bool) (h : Pre3 m p q = false) :
    imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) X) = true := by
  have hp : (Nat.beq q.length (pow2 m) && Nat.blt (idxB q) (idxB p)) = false := h
  cases e1 : Nat.beq q.length (pow2 m) with
  | false => rfl
  | true =>
    rw [e1] at hp
    have e2 : Nat.blt (idxB q) (idxB p) = false := hp
    rw [e2]; rfl

theorem q3B_nopre (m L : Nat) (p q d' d : List Bool) (h : Pre3 m p q = false) :
    Q3B m L p q d' d = (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) && true)) := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabZ m d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabZ m d) q)))) = _
  rw [pre_imp m p q _ h]

theorem q3B_q (m L : Nat) (p q q' d' d : List Bool) (h : Pre3 m p q = false) (h' : Pre3 m p q' = false) :
    Q3B m L p q d' d = Q3B m L p q' d' d :=
  (q3B_nopre m L p q d' d h).trans (q3B_nopre m L p q' d' d h').symm

theorem pre_nil (m : Nat) (p : List Bool) : Pre3 m p [] = false := by
  have hp := pow2_pos m
  show (Nat.beq 0 (pow2 m) && _) = false
  cases e : pow2 m with
  | zero => rw [e] at hp; exact absurd hp (Nat.lt_irrefl 0)
  | succ k => rfl

theorem q3B_plen (m L : Nat) (p q d' d : List Bool) (h : Q3B m L p q d' d = true) : p.length = pow2 m :=
  Nat.eq_of_beq_eq_true (Found.Pnp8.and_l h)

theorem pre_len (m : Nat) (p q : List Bool) (h : Pre3 m p q = true) : q.length = pow2 m :=
  Nat.eq_of_beq_eq_true (Found.Pnp8.and_l h)

theorem le_enc (u w : List Bool) : u.length <= (enc u w).length := by
  rw [Found.Pnp322.len_enc]
  exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

theorem v2_false (m Lf : Nat -> Nat) (b : PE) (z : List Bool) :
    V2c m Lf b z = false <-> forall y, y.length <= pe b z.length -> V1c m Lf b (enc z y) = true := by
  refine ⟨fun h y hy => ?_, fun h => ?_⟩
  · cases e : V1c m Lf b (enc z y) with
    | true => rfl
    | false =>
      have : V2c m Lf b z = true := (exB_iff _ _).2 ⟨y, hy, by rw [e]; rfl⟩
      rw [h] at this; exact Bool.noConfusion this
  · cases e : V2c m Lf b z with
    | false => rfl
    | true =>
      obtain ⟨y, hy, hv⟩ := (exB_iff _ _).1 e
      rw [h y hy] at hv; exact Bool.noConfusion hv

theorem v1_iff (m Lf : Nat -> Nat) (b : PE) (x p y : List Bool) :
    V1c m Lf b (enc (enc x p) y) = true <-> Exists fun d => d.length <= pe b (enc (enc x p) y).length /\
      (Q3B (m x.length) (Lf x.length) p (splitE y).1 (splitE y).2 d && rdW p (idxB (tkL (m x.length) x))) = true :=
  (exB_iff _ _).trans ⟨fun ⟨d, hd, hv⟩ => ⟨d, hd, by rw [v0_enc, nn] at hv; exact hv⟩,
    fun ⟨d, hd, hv⟩ => ⟨d, hd, by rw [v0_enc, nn]; exact hv⟩⟩

theorem and_tt {a c : Bool} (ha : a = true) (hc : c = true) : (a && c) = true := by rw [ha, hc]; rfl

theorem kan_sig3 (m Lf : Nat -> Nat) (b : PE) (hb : forall n, pow2 (m n) + pow2 (m n) + (Lf n + 3) <= pe b n)
    (hh : forall n, pow2 (Lf n + 1) <= pow2 (pow2 (m n))) (hV : InPrm (V0c m Lf)) : SigK 3 (KanZ m Lf) := by
  refine ⟨V2c m Lf b, b, sig_step 1 (V1c m Lf b) b (sig_step 0 (V0c m Lf) b hV), fun x => ?_⟩
  have hbx := hb x.length
  refine (kan_q3B m Lf x (hh x.length)).trans ⟨fun ⟨p, hq, hr⟩ => ?_, fun ⟨p, hp, h2⟩ => ?_⟩
  · obtain ⟨d0, hd0⟩ := hq [] []
    have hpl : p.length = pow2 (m x.length) := q3B_plen _ _ p [] [] d0 hd0
    refine ⟨p, ?_, ?_⟩
    · rw [hpl]
      exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hbx)
    · have hf : V2c m Lf b (enc x p) = false := (v2_false m Lf b (enc x p)).2 (fun y _ => by
        obtain ⟨d, hd⟩ := hq (splitE y).1 (splitE y).2
        have hn : x.length <= (enc (enc x p) y).length :=
          Nat.le_trans (le_enc x p) (le_enc (enc x p) y)
        have hL : Lf x.length <= pe b (enc (enc x p) y).length :=
          Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right (Lf x.length) 3) (Nat.le_add_left _ _)) hbx)
            (pe_mono _ _ hn b)
        cases e : Pre3 (m x.length) p (splitE y).1 with
        | true => exact (v1_iff m Lf b x p y).2 ⟨d, Nat.le_trans (q3B_dlen _ _ p _ _ d hd e) hL, and_tt hd hr⟩
        | false =>
          refine (v1_iff m Lf b x p y).2 ⟨[], Nat.zero_le _, and_tt ?_ hr⟩
          rw [q3B_free _ _ p _ _ [] d e]; exact hd)
      show (!(V2c m Lf b (enc x p))) = true
      rw [hf]; rfl
  · have hf : V2c m Lf b (enc x p) = false := by
      cases e : V2c m Lf b (enc x p) with
      | false => rfl
      | true =>
        have h2' : (!(V2c m Lf b (enc x p))) = true := h2
        rw [e] at h2'; exact Bool.noConfusion h2'
    have hall := (v2_false m Lf b (enc x p)).1 hf
    have key : forall q d' : List Bool, Exists fun d => Q3B (m x.length) (Lf x.length) p q d' d = true /\
        rdW p (idxB (tkL (m x.length) x)) = true := fun q d' => by
      have hq : Exists fun qs : List Bool => qs.length <= pow2 (m x.length) /\
          forall d, Q3B (m x.length) (Lf x.length) p qs d' d = Q3B (m x.length) (Lf x.length) p q d' d := by
        cases e : Pre3 (m x.length) p q with
        | true => exact ⟨q, Nat.le_of_eq (pre_len _ p q e), fun _ => rfl⟩
        | false => exact ⟨[], Nat.zero_le _, fun d => q3B_q _ _ p [] q d' d (pre_nil _ p) e⟩
      obtain ⟨qs, hqs, eq⟩ := hq
      have hd' : Exists fun ds : List Bool => ds.length <= Lf x.length + 1 /\
          forall d, Q3B (m x.length) (Lf x.length) p qs ds d = Q3B (m x.length) (Lf x.length) p qs d' d := by
        cases Nat.lt_or_ge (Lf x.length) d'.length with
        | inl lt => exact ⟨Found.Pnp777.zs (Lf x.length + 1), Nat.le_of_eq (Found.Pnp777.len_zs _),
            fun d => q3B_long _ _ p qs _ d' d (by rw [Found.Pnp777.len_zs]; exact Nat.lt_succ_self _) lt⟩
        | inr ge => exact ⟨d', Nat.le_succ_of_le ge, fun _ => rfl⟩
      obtain ⟨ds, hds, ed⟩ := hd'
      have hy : (enc qs ds).length <= pe b (enc x p).length := by
        rw [Found.Pnp322.len_enc]
        exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hqs hqs) (Nat.add_le_add_right hds 2))
          (Nat.le_trans hbx (pe_mono _ _ (le_enc x p) b))
      obtain ⟨d, _, hv⟩ := (v1_iff m Lf b x p (enc qs ds)).1 (hall (enc qs ds) hy)
      rw [splitE_enc] at hv
      exact ⟨d, by rw [← eq d, ← ed d]; exact Found.Pnp8.and_l hv, Found.Pnp8.and_r hv⟩
    obtain ⟨_, _, hr⟩ := key [] []
    exact ⟨p, fun q d' => match key q d' with | ⟨d, hd, _⟩ => ⟨d, hd⟩, hr⟩

end Found.Pnp992

#print axioms Found.Pnp992.q3B_iff
#print axioms Found.Pnp992.kan_q3B
#print axioms Found.Pnp992.q3B_free
#print axioms Found.Pnp992.q3B_dlen
#print axioms Found.Pnp992.pow2_pos
#print axioms Found.Pnp992.ble_false
#print axioms Found.Pnp992.q3B_long
#print axioms Found.Pnp992.splitE_enc
#print axioms Found.Pnp992.v0_enc
#print axioms Found.Pnp992.nn
#print axioms Found.Pnp992.sig_step
#print axioms Found.Pnp992.pre_imp
#print axioms Found.Pnp992.q3B_nopre
#print axioms Found.Pnp992.q3B_q
#print axioms Found.Pnp992.pre_nil
#print axioms Found.Pnp992.q3B_plen
#print axioms Found.Pnp992.pre_len
#print axioms Found.Pnp992.le_enc
#print axioms Found.Pnp992.v2_false
#print axioms Found.Pnp992.v1_iff
#print axioms Found.Pnp992.and_tt
#print axioms Found.Pnp992.kan_sig3
