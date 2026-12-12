/-
  T330 piece 983. found/Pnp983 -- Kannan's language at the third level (route (a)-3: the levels
  of SigK are Boolean languages; with the bounded searches of Pnp977 the language KanS is the
  third level over one concrete check V0c, so KanS is in SigK 3 as soon as V0c is in P_RM).

  splitE z = (fET z, sET z) undoes enc (Pnp261, Pnp965, both computed on every string):
  splitE (enc x w) = (x, w). V0c reads x, p, the pair (q, d') and d back from
  enc (enc (enc x p) (enc q d')) d and rejects exactly when Q3B and the bit of p at x both hold.
  V1c and V2c are the bounded searches over V0c and V1c. For a polynomial b above
  2^m + 2^m + L + 2 and the length condition of Kannan's language, kan_sig3: InPrm V0c gives
  SigK 3 (KanS m Lf). The quantified strings are bounded by Pnp980: d by L when it matters and
  [] otherwise, d' by L or replaced by [], q by 2^m or replaced by [].
    * splitE, V0c, V1c, V2c; splitE_enc, v0_enc, nn, sig_step, pre_imp, q3B_nopre, q3B_q, pre_nil,
      q3B_plen, pre_len, le_enc, v2_false, kan_sig3.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp977
import found.Pnp980
import found.Pnp914
import found.Pnp322
import found.Pnp965

namespace Found.Pnp983

open Found.Pnp3 (PE pe pe_mono)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp17 (eqL)
open Found.Pnp679 (rdW)
open Found.Pnp760 (tabD)
open Found.Pnp775 (idxB tkL)
open Found.Pnp777 (KanS)
open Found.Owf4 (InPrm)
open Found.Pnp914 (SigK)
open Found.Pnp920 (imp Q3B kan_q3B)
open Found.Pnp977 (exB exB_iff)
open Found.Pnp980 (Pre3 q3B_free q3B_dlen q3B_long pow2_pos)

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
    Q3B m L p q d' d = (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) && true)) := by
  show (Nat.beq p.length (pow2 m) && (imp (Nat.ble d'.length L) (!(eqL (tabD (fun _ => m) [] d') p)) &&
      imp (Nat.beq q.length (pow2 m)) (imp (Nat.blt (idxB q) (idxB p)) (Nat.ble d.length L && eqL (tabD (fun _ => m) [] d) q)))) = _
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

theorem kan_sig3 (m Lf : Nat -> Nat) (b : PE) (hb : forall n, pow2 (m n) + pow2 (m n) + (Lf n + 2) <= pe b n)
    (hh : forall n, pow2 (Lf n + 1) <= pow2 (pow2 (m n))) (hV : InPrm (V0c m Lf)) : SigK 3 (KanS m Lf) := by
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
          Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ _)) (Nat.le_add_left _ _)) hbx)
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
      have hd' : Exists fun ds : List Bool => ds.length <= Lf x.length /\
          forall d, Q3B (m x.length) (Lf x.length) p qs ds d = Q3B (m x.length) (Lf x.length) p qs d' d := by
        cases Nat.lt_or_ge (Lf x.length) d'.length with
        | inl lt => exact ⟨[], Nat.zero_le _, fun d => (q3B_long _ _ p qs d' d lt).symm⟩
        | inr ge => exact ⟨d', ge, fun _ => rfl⟩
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

end Found.Pnp983

#print axioms Found.Pnp983.splitE_enc
#print axioms Found.Pnp983.v0_enc
#print axioms Found.Pnp983.nn
#print axioms Found.Pnp983.sig_step
#print axioms Found.Pnp983.pre_imp
#print axioms Found.Pnp983.q3B_nopre
#print axioms Found.Pnp983.q3B_q
#print axioms Found.Pnp983.pre_nil
#print axioms Found.Pnp983.q3B_plen
#print axioms Found.Pnp983.pre_len
#print axioms Found.Pnp983.le_enc
#print axioms Found.Pnp983.v2_false
#print axioms Found.Pnp983.v1_iff
#print axioms Found.Pnp983.and_tt
#print axioms Found.Pnp983.kan_sig3
