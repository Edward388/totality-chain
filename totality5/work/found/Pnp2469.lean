/-
  T330 piece 2469. found/Pnp2469 -- W37 tool (b), step 4: any depth of MOD_3, AND, OR, NOT over bottom MOD_2 gates.
  Walls avoided: B6/W38 (MOD_2 gates are exact characters at the bottom, never approximated), W39 (no gate is killed),
  W8 (support size, not degree), and the depth limit of Pnp2468. Over F_3 every gate above the bottom is exact: MOD_3 is
  the square of the sum (Fermat), NOT is 1 + 2b, AND is the product, OR is 1 - prod (1 - b). So a formula of the class
  CF (bottom MOD_2 gates of literals, literals, then NOT, MOD_3, AND, OR of any fan-in) is, as an F_3 function, an
  explicit sum of characters rep f, of length at most bnd f (rep_len), where bnd squares at MOD_3 gates and multiplies at
  AND/OR gates. Since AND_n needs 2^n characters, a CF formula computing AND_n has 2^n <= bnd f (cc3_and).
    * CF, CFL, toAF, toAFL, VC, VCL, E, scale, sumF, sumF_app, sumF_scale, sumF_mulP, sumF_prod, tab_sumF, rep, repS,
      repP, repQ, bnd, sB, pB, qB, len_scale, rep_len, z lemmas, rep_ok, repS_ok, repP_ok, repQ_ok, cc3_and.
  CIC dependence: none.
-/
import found.Pnp2468
import lib.Semi
namespace Found.Pnp2469
set_option autoImplicit false
open Found.Pnp815 (AF AFL evA allA anyA)
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (xorS prodL mulP len_prod len_app len_mulP)
open Found.Pnp2468

mutual
/-- Formulas with MOD_2 gates only at the bottom, over literals. -/
inductive CF where
  | bot : List (Prod Bool Nat) -> CF
  | lit : Bool -> Nat -> CF
  | neg : CF -> CF
  | mod3 : CFL -> CF
  | and : CFL -> CF
  | or : CFL -> CF
inductive CFL where
  | nil : CFL
  | cons : CF -> CFL -> CFL
end

mutual
def toAF : CF -> AF
  | .bot g => .modG 2 (gl g)
  | .lit s i => litA (s, i)
  | .neg f => .neg (toAF f)
  | .mod3 l => .modG 3 (toAFL l)
  | .and l => .andG (toAFL l)
  | .or l => .orG (toAFL l)
def toAFL : CFL -> AFL
  | .nil => .nil
  | .cons f l => .cons (toAF f) (toAFL l)
end

mutual
/-- All variables are below n. -/
def VC (n : Nat) : CF -> Prop
  | .bot g => VL n g
  | .lit _ i => i < n
  | .neg f => VC n f
  | .mod3 l => VCL n l
  | .and l => VCL n l
  | .or l => VCL n l
def VCL (n : Nat) : CFL -> Prop
  | .nil => True
  | .cons f l => VC n f /\ VCL n l
end

/-- The empty set. -/
def E : Nat -> Bool := fun _ => false

def scale (c : Z3) : List (Prod Z3 (Nat -> Bool)) -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | p :: L => (zmul c p.1, p.2) :: scale c L

/-- The function of a character sum. -/
def sumF (n : Nat) : List (Prod Z3 (Nat -> Bool)) -> (Nat -> Bool) -> Z3
  | [], _ => a0
  | p :: L, x => zadd (zmul p.1 (chiF n p.2 x)) (sumF n L x)

theorem z_assoc : forall a b c : Z3, zadd (zadd a b) c = zadd a (zadd b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem z_mass : forall a b c : Z3, zmul (zmul a b) c = zmul a (zmul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem z_dl : forall a b c : Z3, zmul a (zadd b c) = zadd (zmul a b) (zmul a c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem z_dr : forall a b c : Z3, zmul (zadd a b) c = zadd (zmul a c) (zmul b c) := by
  intro a b c; cases a <;> cases b <;> cases c <;> rfl
theorem z_add0 : forall a : Z3, zadd a a0 = a := by intro a; cases a <;> rfl
theorem z_mul0 : forall a : Z3, zmul a a0 = a0 := by intro a; cases a <;> rfl

theorem sumF_app (n : Nat) (x : Nat -> Bool) : forall A B : List (Prod Z3 (Nat -> Bool)),
    sumF n (A ++ B) x = zadd (sumF n A x) (sumF n B x)
  | [], _ => rfl
  | p :: A, B => by
    show zadd (zmul p.1 (chiF n p.2 x)) (sumF n (A ++ B) x) = zadd (zadd (zmul p.1 (chiF n p.2 x)) (sumF n A x)) (sumF n B x)
    rw [sumF_app n x A B, z_assoc]

theorem sumF_scale (n : Nat) (x : Nat -> Bool) (c : Z3) : forall L : List (Prod Z3 (Nat -> Bool)),
    sumF n (scale c L) x = zmul c (sumF n L x)
  | [] => by show a0 = zmul c a0; rw [z_mul0]
  | p :: L => by
    show zadd (zmul (zmul c p.1) (chiF n p.2 x)) (sumF n (scale c L) x) = zmul c (zadd (zmul p.1 (chiF n p.2 x)) (sumF n L x))
    rw [sumF_scale n x c L, z_dl, z_mass]

theorem sumF_mulP (n : Nat) (x : Nat -> Bool) (p : Prod Z3 (Nat -> Bool)) : forall M : List (Prod Z3 (Nat -> Bool)),
    sumF n (mulP p M) x = zmul (zmul p.1 (chiF n p.2 x)) (sumF n M x)
  | [] => by show a0 = zmul _ a0; rw [z_mul0]
  | q :: M => by
    show zadd (zmul (zmul p.1 q.1) (chiF n (xorS p.2 q.2) x)) (sumF n (mulP p M) x) =
      zmul (zmul p.1 (chiF n p.2 x)) (zadd (zmul q.1 (chiF n q.2 x)) (sumF n M x))
    rw [sumF_mulP n x p M, chiF_xor, z_dl, z4]

theorem sumF_prod (n : Nat) (x : Nat -> Bool) : forall L M : List (Prod Z3 (Nat -> Bool)),
    sumF n (prodL L M) x = zmul (sumF n L x) (sumF n M x)
  | [], _ => rfl
  | p :: L, M => by
    show sumF n (mulP p M ++ prodL L M) x = zmul (zadd (zmul p.1 (chiF n p.2 x)) (sumF n L x)) (sumF n M x)
    rw [sumF_app, sumF_mulP, sumF_prod n x L M, z_dr]

theorem tab_sumF (n : Nat) : forall L : List (Prod Z3 (Nat -> Bool)), tab n (sumF n L) = sumChi n L
  | [] => tab_zero n
  | p :: L => by
    show tab n (fun x => zadd (zmul p.1 (chiF n p.2 x)) (sumF n L x)) = tadd n (tsc p.1 n (chiT n p.2)) (sumChi n L)
    rw [tab_add, tab_sc, tab_chi, tab_sumF n L]

mutual
/-- The character sum of a formula. -/
def rep : CF -> List (Prod Z3 (Nat -> Bool))
  | .bot g => [(a2, E), (epsL g, indL g)]
  | .lit s i => [(a2, E), (cond s a1 a2, ind i)]
  | .neg f => (a1, E) :: scale a2 (rep f)
  | .mod3 l => prodL (repS l) (repS l)
  | .and l => repP l
  | .or l => (a1, E) :: scale a2 (repQ l)
def repS : CFL -> List (Prod Z3 (Nat -> Bool))
  | .nil => []
  | .cons f l => rep f ++ repS l
def repP : CFL -> List (Prod Z3 (Nat -> Bool))
  | .nil => [(a1, E)]
  | .cons f l => prodL (rep f) (repP l)
def repQ : CFL -> List (Prod Z3 (Nat -> Bool))
  | .nil => [(a1, E)]
  | .cons f l => prodL ((a1, E) :: scale a2 (rep f)) (repQ l)
end

mutual
/-- The bound on the number of characters. -/
def bnd : CF -> Nat
  | .bot _ => 2
  | .lit _ _ => 2
  | .neg f => bnd f + 1
  | .mod3 l => sB l * sB l
  | .and l => pB l
  | .or l => qB l + 1
def sB : CFL -> Nat
  | .nil => 0
  | .cons f l => bnd f + sB l
def pB : CFL -> Nat
  | .nil => 1
  | .cons f l => bnd f * pB l
def qB : CFL -> Nat
  | .nil => 1
  | .cons f l => (bnd f + 1) * qB l
end

theorem len_scale (c : Z3) : forall L : List (Prod Z3 (Nat -> Bool)), (scale c L).length = L.length
  | [] => rfl
  | _ :: L => congrArg Nat.succ (len_scale c L)

mutual
theorem rep_len : forall f : CF, (rep f).length <= bnd f
  | .bot _ => Nat.le_refl 2
  | .lit _ _ => Nat.le_refl 2
  | .neg f => by
    show (scale a2 (rep f)).length + 1 <= bnd f + 1
    rw [len_scale]; exact Nat.succ_le_succ (rep_len f)
  | .mod3 l => by
    show (prodL (repS l) (repS l)).length <= sB l * sB l
    rw [len_prod]; exact Nat.mul_le_mul (repS_len l) (repS_len l)
  | .and l => repP_len l
  | .or l => by
    show (scale a2 (repQ l)).length + 1 <= qB l + 1
    rw [len_scale]; exact Nat.succ_le_succ (repQ_len l)
theorem repS_len : forall l : CFL, (repS l).length <= sB l
  | .nil => Nat.le_refl 0
  | .cons f l => by
    show (rep f ++ repS l).length <= bnd f + sB l
    rw [len_app]; exact Nat.add_le_add (rep_len f) (repS_len l)
theorem repP_len : forall l : CFL, (repP l).length <= pB l
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (prodL (rep f) (repP l)).length <= bnd f * pB l
    rw [len_prod]; exact Nat.mul_le_mul (rep_len f) (repP_len l)
theorem repQ_len : forall l : CFL, (repQ l).length <= qB l
  | .nil => Nat.le_refl 1
  | .cons f l => by
    show (prodL ((a1, E) :: scale a2 (rep f)) (repQ l)).length <= (bnd f + 1) * qB l
    rw [len_prod]
    show ((scale a2 (rep f)).length + 1) * (repQ l).length <= (bnd f + 1) * qB l
    rw [len_scale]; exact Nat.mul_le_mul (Nat.succ_le_succ (rep_len f)) (repQ_len l)
end

theorem emb_not : forall b : Bool, emb (!b) = zadd a1 (zmul a2 (emb b)) := by intro b; cases b <;> rfl
theorem emb_andb : forall a b : Bool, emb (a && b) = zmul (emb a) (emb b) := by intro a b; cases a <;> cases b <;> rfl
theorem emb_orb : forall a b : Bool, zadd a1 (zmul a2 (emb (a || b))) =
    zmul (zadd a1 (zmul a2 (emb a))) (zadd a1 (zmul a2 (emb b))) := by intro a b; cases a <;> cases b <;> rfl
theorem z_back : forall b : Bool, emb b = zadd a1 (zmul a2 (zadd a1 (zmul a2 (emb b)))) := by intro b; cases b <;> rfl

theorem chiE (n : Nat) (x : Nat -> Bool) : chiF n E x = a1 := chiF_nil n x

mutual
theorem rep_ok (n : Nat) (x : Nat -> Bool) : forall f : CF, VC n f -> emb (evA x (toAF f)) = sumF n (rep f) x
  | .bot g, hv => by
    show emb (evA x (.modG 2 (gl g))) = zadd (zmul a2 (chiF n E x)) (zadd (zmul (epsL g) (chiF n (indL g) x)) a0)
    rw [gate_val n x g hv, z_add0]; rfl
  | .lit s i, hv => by
    show emb (evA x (litA (s, i))) = zadd (zmul a2 (chiF n E x)) (zadd (zmul (cond s a1 a2) (chiF n (ind i) x)) a0)
    rw [emb_pm, pm_lit, chiE, chiF_ind n i x hv, z_add0]; rfl
  | .neg f, hv => by
    show emb (!evA x (toAF f)) = zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (rep f)) x)
    rw [emb_not, sumF_scale, rep_ok n x f hv, chiE]; rfl
  | .mod3 l, hv => by
    show emb (evA x (.modG 3 (toAFL l))) = sumF n (prodL (repS l) (repS l)) x
    rw [emb_top, sumF_prod, repS_ok n x l hv]
  | .and l, hv => by
    show emb (allA x (toAFL l)) = sumF n (repP l) x
    exact repP_ok n x l hv
  | .or l, hv => by
    show emb (anyA x (toAFL l)) = zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (repQ l)) x)
    rw [sumF_scale, ← repQ_ok n x l hv, chiE, z_back (anyA x (toAFL l))]
    cases anyA x (toAFL l) <;> rfl
theorem repS_ok (n : Nat) (x : Nat -> Bool) : forall l : CFL, VCL n l -> sumZ x (toAFL l) = sumF n (repS l) x
  | .nil, _ => rfl
  | .cons f l, hv => by
    show zadd (emb (evA x (toAF f))) (sumZ x (toAFL l)) = sumF n (rep f ++ repS l) x
    rw [sumF_app, rep_ok n x f hv.1, repS_ok n x l hv.2]
theorem repP_ok (n : Nat) (x : Nat -> Bool) : forall l : CFL, VCL n l -> emb (allA x (toAFL l)) = sumF n (repP l) x
  | .nil, _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | .cons f l, hv => by
    show emb (evA x (toAF f) && allA x (toAFL l)) = sumF n (prodL (rep f) (repP l)) x
    rw [emb_andb, sumF_prod, rep_ok n x f hv.1, repP_ok n x l hv.2]
theorem repQ_ok (n : Nat) (x : Nat -> Bool) : forall l : CFL, VCL n l ->
    zadd a1 (zmul a2 (emb (anyA x (toAFL l)))) = sumF n (repQ l) x
  | .nil, _ => by show a1 = zadd (zmul a1 (chiF n E x)) a0; rw [chiE]; rfl
  | .cons f l, hv => by
    show zadd a1 (zmul a2 (emb (evA x (toAF f) || anyA x (toAFL l)))) =
      sumF n (prodL ((a1, E) :: scale a2 (rep f)) (repQ l)) x
    rw [emb_orb, sumF_prod, repQ_ok n x l hv.2]
    show zmul (zadd a1 (zmul a2 (emb (evA x (toAF f))))) (sumF n (repQ l) x) =
      zmul (zadd (zmul a1 (chiF n E x)) (sumF n (scale a2 (rep f)) x)) (sumF n (repQ l) x)
    rw [sumF_scale, rep_ok n x f hv.1, chiE]; rfl
end

/-- **AND_n against MOD_3/AND/OR/NOT over bottom MOD_2 gates**: a formula of the class CF with variables < n that
  computes AND of the first n bits has 2^n <= bnd f. -/
theorem cc3_and (n : Nat) (f : CF) (hv : VC n f) (h : forall x, evA x (toAF f) = andB n x) : 2 ^ n <= bnd f := by
  have e1 : tab n (sumF n (rep f)) = andT n := by
    rw [← tab_congr n _ _ (fun x => rep_ok n x f hv), tab_congr n _ _ (fun x => by rw [h x, emb_and]), tab_and]
  rw [tab_sumF] at e1
  exact Nat.le_trans (and_rank n _ e1) (rep_len f)

end Found.Pnp2469

#print axioms Found.Pnp2469.z_assoc
#print axioms Found.Pnp2469.z_mass
#print axioms Found.Pnp2469.z_dl
#print axioms Found.Pnp2469.z_dr
#print axioms Found.Pnp2469.z_add0
#print axioms Found.Pnp2469.z_mul0
#print axioms Found.Pnp2469.sumF_app
#print axioms Found.Pnp2469.sumF_scale
#print axioms Found.Pnp2469.sumF_mulP
#print axioms Found.Pnp2469.sumF_prod
#print axioms Found.Pnp2469.tab_sumF
#print axioms Found.Pnp2469.len_scale
#print axioms Found.Pnp2469.rep_len
#print axioms Found.Pnp2469.repS_len
#print axioms Found.Pnp2469.repP_len
#print axioms Found.Pnp2469.repQ_len
#print axioms Found.Pnp2469.emb_not
#print axioms Found.Pnp2469.emb_andb
#print axioms Found.Pnp2469.emb_orb
#print axioms Found.Pnp2469.z_back
#print axioms Found.Pnp2469.chiE
#print axioms Found.Pnp2469.rep_ok
#print axioms Found.Pnp2469.repS_ok
#print axioms Found.Pnp2469.repP_ok
#print axioms Found.Pnp2469.repQ_ok
#print axioms Found.Pnp2469.cc3_and
