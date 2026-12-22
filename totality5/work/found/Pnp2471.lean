/-
  T330 piece 2471. found/Pnp2471 -- W37 tool (g), step 1: MOD_3/AND/OR/NOT of any depth over sparse atoms.
  Walls avoided: B6/W38 (atoms are exact F_3 character sums, nothing is approximated), W41 (nothing is killed), W8
  (support size, not degree). Generalises Pnp2469/2470: the bottom layer may be any formula a together with a list L
  of characters that represents it exactly over F_3 (emb (evA x a) = sumF n L x). Bottom MOD_2 gates of literals
  (Pnp2468.gate_val) and, in the next piece, MOD_2 of AND_k gates are such atoms. The F_3 table of a formula over
  atoms is a sum of at most bndG f characters (repG_len, repG_ok); AND_n forces 2^n <= bndG f (cg_and), and with depth d,
  fan-in and atom length at most B, AND/OR fan-in at most K: 2^n <= B^((2K+4)^d) (cg_size).
    * CG, CGL, toAG, toAGL, VG, VGL, repG, repGS, repGP, repGQ, bndG, sBG, pBG, qBG, repG_len, repG_ok, cg_and, AllG,
      lenG, sBG_le, pBG_le, qBG_le, DG, DGL, bndG_pow, allG_pow, cg_size.
  CIC dependence: none.
-/
import found.Pnp2470
import lib.Semi
namespace Found.Pnp2471
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod len_app)
open Found.Pnp2468 (tab chiF emb andB emb_top tab_congr emb_and tab_and sumZ)
open Found.Pnp2469 (E scale sumF sumF_app sumF_scale sumF_prod tab_sumF len_scale emb_not emb_andb emb_orb z_back chiE)
open Found.Pnp2470 (lenC pw1 pw_le pw_base succ_pw ar_neg ar_mod ar_and ar_or two_le pow_add' pow_mul')

mutual
/-- Formulas over sparse atoms. -/
inductive CG where
  | atom : AF -> List (Prod Z3 (Nat -> Bool)) -> CG
  | neg : CG -> CG
  | mod3 : CGL -> CG
  | and : CGL -> CG
  | or : CGL -> CG
inductive CGL where
  | nil : CGL
  | cons : CG -> CGL -> CGL
end

mutual
def toAG : CG -> AF
  | .atom a _ => a
  | .neg f => .neg (toAG f)
  | .mod3 l => .modG 3 (toAGL l)
  | .and l => .andG (toAGL l)
  | .or l => .orG (toAGL l)
def toAGL : CGL -> AFL
  | .nil => .nil
  | .cons f l => .cons (toAG f) (toAGL l)
end

mutual
/-- Every atom is represented exactly by its list, over the first n bits. -/
def VG (n : Nat) : CG -> Prop
  | .atom a L => forall x, emb (evA x a) = sumF n L x
  | .neg f => VG n f
  | .mod3 l => VGL n l
  | .and l => VGL n l
  | .or l => VGL n l
def VGL (n : Nat) : CGL -> Prop
  | .nil => True
  | .cons f l => VG n f /\ VGL n l
end

mutual
def repG : CG -> List (Prod Z3 (Nat -> Bool))
  | .atom _ L => L
  | .neg f => (a1, E) :: scale a2 (repG f)
  | .mod3 l => prodL (repGS l) (repGS l)
  | .and l => repGP l
  | .or l => (a1, E) :: scale a2 (repGQ l)
def repGS : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => []
  | .cons f l => repG f ++ repGS l
def repGP : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => [(a1, E)]
  | .cons f l => prodL (repG f) (repGP l)
def repGQ : CGL -> List (Prod Z3 (Nat -> Bool))
  | .nil => [(a1, E)]
  | .cons f l => prodL ((a1, E) :: scale a2 (repG f)) (repGQ l)
end

mutual
def bndG : CG -> Nat
  | .atom _ L => L.length
  | .neg f => bndG f + 1
  | .mod3 l => sBG l * sBG l
  | .and l => pBG l
  | .or l => qBG l + 1
def sBG : CGL -> Nat
  | .nil => 0
  | .cons f l => bndG f + sBG l
def pBG : CGL -> Nat
  | .nil => 1
  | .cons f l => bndG f * pBG l
def qBG : CGL -> Nat
  | .nil => 1
  | .cons f l => (bndG f + 1) * qBG l
end

mutual
theorem repG_len : forall f : CG, (repG f).length <= bndG f
  | .atom _ L => Nat.le_refl L.length
  | .neg f => by
    show (scale a2 (repG f)).length + 1 <= bndG f + 1
    rw [len_scale]; exact Nat.succ_le_succ (repG_len f)
  | .mod3 l => by
    show (prodL (repGS l) (repGS l)).length <= sBG l * sBG l
    rw [len_prod]; exact Nat.mul_le_mul (repGS_len l) (repGS_len l)
  | .and l => repGP_len l
  | .or l => by
    show (scale a2 (repGQ l)).length + 1 <= qBG l + 1
    rw [len_scale]; exact Nat.succ_le_succ (repGQ_len l)
theorem repGS_len : forall l : CGL, (repGS l).length <= sBG l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (repG f ++ repGS l).length <= bndG f + sBG l
    rw [len_app]; exact Nat.add_le_add (repG_len f) (repGS_len l)
theorem repGP_len : forall l : CGL, (repGP l).length <= pBG l
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (prodL (repG f) (repGP l)).length <= bndG f * pBG l
    rw [len_prod]; exact Nat.mul_le_mul (repG_len f) (repGP_len l)
theorem repGQ_len : forall l : CGL, (repGQ l).length <= qBG l
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (prodL ((a1, E) :: scale a2 (repG f)) (repGQ l)).length <= (bndG f + 1) * qBG l
    rw [len_prod]
    show ((scale a2 (repG f)).length + 1) * (repGQ l).length <= (bndG f + 1) * qBG l
    rw [len_scale]; exact Nat.mul_le_mul (Nat.succ_le_succ (repG_len f)) (repGQ_len l)
end

mutual
theorem repG_ok (n : Nat) (x : Nat -> Bool) : forall f : CG, VG n f -> emb (evA x (toAG f)) = sumF n (repG f) x
  | .atom _ _, hv => hv x
  | .neg f, hv => by
    show emb (!evA x (toAG f)) = zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (repG f)) x)
    rw [emb_not, sumF_scale, repG_ok n x f hv, chiE]; rfl
  | .mod3 l, hv => by
    show emb (evA x (.modG 3 (toAGL l))) = sumF n (prodL (repGS l) (repGS l)) x
    rw [emb_top, sumF_prod, repGS_ok n x l hv]
  | .and l, hv => by
    show emb (allA x (toAGL l)) = sumF n (repGP l) x
    exact repGP_ok n x l hv
  | .or l, hv => by
    show emb (anyA x (toAGL l)) = zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (repGQ l)) x)
    rw [sumF_scale, ← repGQ_ok n x l hv, chiE, z_back (anyA x (toAGL l))]
    cases anyA x (toAGL l) <;> rfl
theorem repGS_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> sumZ x (toAGL l) = sumF n (repGS l) x
  | .nil, _ => rfl
  | .cons f l, hv => by
    show zadd (emb (evA x (toAG f))) (sumZ x (toAGL l)) = sumF n (repG f ++ repGS l) x
    rw [sumF_app, repG_ok n x f hv.1, repGS_ok n x l hv.2]
theorem repGP_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l -> emb (allA x (toAGL l)) = sumF n (repGP l) x
  | .nil, _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | .cons f l, hv => by
    show emb (evA x (toAG f) && allA x (toAGL l)) = sumF n (prodL (repG f) (repGP l)) x
    rw [emb_andb, sumF_prod, repG_ok n x f hv.1, repGP_ok n x l hv.2]
theorem repGQ_ok (n : Nat) (x : Nat -> Bool) : forall l : CGL, VGL n l ->
    zadd a1 (zmul a2 (emb (anyA x (toAGL l)))) = sumF n (repGQ l) x
  | .nil, _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | .cons f l, hv => by
    show zadd a1 (zmul a2 (emb (evA x (toAG f) || anyA x (toAGL l)))) =
      sumF n (prodL ((a1, E) :: scale a2 (repG f)) (repGQ l)) x
    rw [emb_orb, sumF_prod, repGQ_ok n x l hv.2]
    show zmul (zadd a1 (zmul a2 (emb (evA x (toAG f))))) (sumF n (repGQ l) x) =
      zmul (zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (repG f)) x)) (sumF n (repGQ l) x)
    rw [sumF_scale, repG_ok n x f hv.1, chiE]; rfl
end

/-- **AND_n over sparse atoms.** -/
theorem cg_and (n : Nat) (f : CG) (hv : VG n f) (h : forall x, evA x (toAG f) = andB n x) : 2 ^ n <= bndG f := by
  have e1 : tab n (sumF n (repG f)) = andT n := by
    rw [← tab_congr n _ _ (fun x => repG_ok n x f hv), tab_congr n _ _ (fun x => by rw [h x, emb_and]), tab_and]
  rw [tab_sumF] at e1
  exact Nat.le_trans (and_rank n _ e1) (repG_len f)

def AllG (q : Nat) : CGL -> Prop
  | .nil => True
  | .cons f l => bndG f <= q /\ AllG q l

def lenG : CGL -> Nat
  | .nil => 0
  | .cons _ l => lenG l + 1

theorem sBG_le (q : Nat) : forall l : CGL, AllG q l -> sBG l <= lenG l * q
  | .nil, _ => Nat.zero_le _
  | .cons f l, h => by
    show bndG f + sBG l <= (lenG l + 1) * q
    have e : (lenG l + 1) * q = q + lenG l * q := by generalize lenG l = a; generalize q = b; lib_nat
    rw [e]
    exact Nat.add_le_add h.1 (sBG_le q l h.2)

theorem pBG_le (q : Nat) : forall l : CGL, AllG q l -> pBG l <= q ^ lenG l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => by
    show bndG f * pBG l <= q ^ (lenG l + 1)
    rw [Nat.pow_succ, Nat.mul_comm (q ^ lenG l)]
    exact Nat.mul_le_mul h.1 (pBG_le q l h.2)

theorem qBG_le (q : Nat) : forall l : CGL, AllG q l -> qBG l <= (q + 1) ^ lenG l
  | .nil, _ => Nat.le_refl 1
  | .cons f l, h => by
    show (bndG f + 1) * qBG l <= (q + 1) ^ (lenG l + 1)
    rw [Nat.pow_succ, Nat.mul_comm ((q + 1) ^ lenG l)]
    exact Nat.mul_le_mul (Nat.succ_le_succ h.1) (qBG_le q l h.2)

mutual
/-- Depth at most d, fan-in and atom length at most B, AND/OR fan-in at most K. -/
def DG (K B : Nat) : Nat -> CG -> Prop
  | _, .atom _ L => L.length <= B
  | 0, .neg _ => False
  | d + 1, .neg f => DG K B d f
  | 0, .mod3 _ => False
  | d + 1, .mod3 l => lenG l <= B /\ DGL K B d l
  | 0, .and _ => False
  | d + 1, .and l => lenG l <= K /\ DGL K B d l
  | 0, .or _ => False
  | d + 1, .or l => lenG l <= K /\ DGL K B d l
def DGL (K B : Nat) : Nat -> CGL -> Prop
  | _, .nil => True
  | d, .cons f l => DG K B d f /\ DGL K B d l
end

mutual
theorem bndG_pow (K B : Nat) (hB : 2 <= B) : forall (f : CG) (d : Nat), DG K B d f -> bndG f <= B ^ ((2 * K + 4) ^ d)
  | .atom _ L, d, h => by
    have hE : 1 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 (2 * K))
    have h1 := pw_le B (Nat.le_trans (Nat.le_succ 1) hB) 1 _ (pw1 _ hE d)
    rw [Found.Pnp2470.pow_one'] at h1
    exact Nat.le_trans h h1
  | .neg f, d + 1, h => by
    have hE : 2 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 2 2) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) (Nat.le_trans (Nat.le_succ 1) hE) d
    have s := succ_pw B hB _ _ (bndG_pow K B hB f d h)
    rw [Nat.pow_succ]
    exact Nat.le_trans s (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_neg _ _ hE he))
  | .mod3 l, d + 1, h => by
    have hE : 1 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) hE d
    have s1 := sBG_le _ l (allG_pow K B hB l d h.2)
    have s2 : sBG l <= B ^ ((2 * K + 4) ^ d + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (B ^ ((2 * K + 4) ^ d))]
      exact Nat.le_trans s1 (Nat.mul_le_mul_right _ h.1)
    show sBG l * sBG l <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [Nat.pow_succ]
    refine Nat.le_trans (Nat.mul_le_mul s2 s2) ?_
    rw [← pow_add']
    exact pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_mod K _ he)
  | .and l, d + 1, h => by
    have s1 := pBG_le _ l (allG_pow K B hB l d h.2)
    have hq := pw1 B (Nat.le_trans (Nat.le_succ 1) hB) ((2 * K + 4) ^ d)
    have s2 := Nat.le_trans s1 (pw_le _ hq _ _ h.1)
    show pBG l <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [← pow_mul'] at s2
    rw [Nat.pow_succ]
    exact Nat.le_trans s2 (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_and K _))
  | .or l, d + 1, h => by
    have hE : 1 <= 2 * K + 4 := Nat.le_trans (Nat.le_add_left 1 3) (Nat.le_add_left 4 (2 * K))
    have he := pw1 (2 * K + 4) hE d
    have s1 := qBG_le _ l (allG_pow K B hB l d h.2)
    have hq : 1 <= B ^ ((2 * K + 4) ^ d) + 1 := Nat.le_add_left 1 _
    have s2 := Nat.le_trans s1 (pw_le _ hq _ _ h.1)
    have s3 := pw_base _ _ K (succ_pw B hB _ _ (Nat.le_refl (B ^ ((2 * K + 4) ^ d))))
    rw [← pow_mul'] at s3
    have s4 := succ_pw B hB _ _ (Nat.le_trans s2 s3)
    show qBG l + 1 <= B ^ ((2 * K + 4) ^ (d + 1))
    rw [Nat.pow_succ]
    exact Nat.le_trans s4 (pw_le B (Nat.le_trans (Nat.le_succ 1) hB) _ _ (ar_or K _ he))
theorem allG_pow (K B : Nat) (hB : 2 <= B) : forall (l : CGL) (d : Nat), DGL K B d l -> AllG (B ^ ((2 * K + 4) ^ d)) l
  | .nil, _, _ => True.intro
  | .cons f l, d, h => ⟨bndG_pow K B hB f d h.1, allG_pow K B hB l d h.2⟩
end

/-- **Size bound over sparse atoms**: depth d, fan-in and atom length at most B, AND/OR fan-in at most K, computing
  AND_n: 2^n <= B^((2K+4)^d). -/
theorem cg_size (n K B d : Nat) (hB : 2 <= B) (f : CG) (hv : VG n f) (hd : DG K B d f)
    (h : forall x, evA x (toAG f) = andB n x) : 2 ^ n <= B ^ ((2 * K + 4) ^ d) :=
  Nat.le_trans (cg_and n f hv h) (bndG_pow K B hB f d hd)

end Found.Pnp2471

#print axioms Found.Pnp2471.repG_len
#print axioms Found.Pnp2471.repGS_len
#print axioms Found.Pnp2471.repGP_len
#print axioms Found.Pnp2471.repGQ_len
#print axioms Found.Pnp2471.repG_ok
#print axioms Found.Pnp2471.repGS_ok
#print axioms Found.Pnp2471.repGP_ok
#print axioms Found.Pnp2471.repGQ_ok
#print axioms Found.Pnp2471.cg_and
#print axioms Found.Pnp2471.sBG_le
#print axioms Found.Pnp2471.pBG_le
#print axioms Found.Pnp2471.qBG_le
#print axioms Found.Pnp2471.bndG_pow
#print axioms Found.Pnp2471.allG_pow
#print axioms Found.Pnp2471.cg_size
