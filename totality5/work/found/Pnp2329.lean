/-
  T330 piece 2329. found/Pnp2329 -- the statements of chain steps 5, 7 and 8 and the links between them (chain 6-7).

  InAccD is ACC0 with the size measured by the length of the formula code (encA), so leaves are counted. Every such
  language has polynomial-size circuits (accD_ppoly: the circuit compA of Pnp2319 has size at most the length of its
  description, bounded by descB of Pnp2322, a polynomial dQ in the code length). The steps of the chain are written
  as propositions:
    S7  : some NP_RM language has no polynomial-size circuits (NP not in P/poly),
    S5  : some NP_RM language is not in InAccD (NP not in ACC0),
    S5f : for every k some NP_RM language has no InAccD formulas of code length (n+1)^k (fixed-polynomial form),
    O0  : NP_RM is not contained in P_RM.
  Proved here: S7 -> O0 (o0_of_s7, the bridge Pnp757.np_sep), S7 -> S5 (s7_s5, from accD_ppoly) and S5 -> S5f
  (s5_s5f). The converse directions are the open part of chain 6-7.
    * gates_lf, size_sumG, dW, dQ, pe_dQ, InAccD, accD_ppoly, pk, pe_pk, InAccDk, dk_d, O0, S7, S5, S5f, o0_of_s7,
      s7_s5, s5_s5f.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp2322
import found.Pnp757

namespace Found.Pnp2329

set_option autoImplicit false

open Found.Pnp3 (PE pe comp pe_comp pe_mono)
open Found.Pnp314 (FmV gatesV)
open Found.Pnp679 (Circ sizeC InPpoly)
open Found.Pnp191 (asg)
open Found.Owf4 (InPrm InNPrm)
open Found.Pnp815 (AF evA dpA)
open Found.Pnp821 (encA)
open Found.Pnp827 (modLe)
open Found.Pnp2319 (compA circ_of)
open Found.Pnp2321 (lf sumG lenD)
open Found.Pnp2322 (descB desc_len)

theorem gates_lf : forall g : FmV (Sum Nat Nat), gatesV g <= lf g
  | .var (.inl _) => Nat.zero_le _
  | .var (.inr _) => Nat.zero_le _
  | .cst _ => Nat.zero_le _
  | .neg f => Nat.le_trans (gates_lf f) (Nat.le_add_right _ 3)
  | .and f g => Nat.add_le_add (Nat.add_le_add (gates_lf f) (gates_lf g)) (Nat.le_succ_of_le (Nat.le_succ 1))
  | .or f g => Nat.add_le_add (Nat.add_le_add (gates_lf f) (gates_lf g)) (Nat.le_succ_of_le (Nat.le_succ 1))

theorem size_sumG : forall C : Circ, sizeC C <= sumG C
  | [] => Nat.le_refl 0
  | g :: C => Nat.add_le_add (Nat.add_le_add_right (gates_lf g) 1) (size_sumG C)

/-- The polynomial descB E M in the variable E. -/
def dW (M : Nat) : PE := .mul (.mul (.add .x (.c 1)) (.add .x (.c 1))) (.c (M + 2))

def dQ (M : Nat) : PE :=
  .add (.add (.mul (dW M) (.add (.add (.add (.mul .x (.add (dW M) (.c 7))) .x) (.mul (.c 4) (dW M))) (.c 41)))
    (dW M)) (.c 2)

theorem pe_dQ (M E : Nat) : pe (dQ M) E = descB E M := rfl

/-- ACC0 with the size measured by the code length of the formula. -/
def InAccD (L : List Bool -> Bool) : Prop :=
  Exists fun e : PE => Exists fun d : Nat => Exists fun M : Nat => forall n : Nat, Exists fun f : AF =>
    (encA f []).length <= pe e n /\ dpA f <= d /\ modLe M f /\ forall x : List Bool, x.length = n -> evA (asg x) f = L x

/-- ACC0 (code-length measure) is contained in P/poly. -/
theorem accD_ppoly (L : List Bool -> Bool) (h : InAccD L) : InPpoly L :=
  match h with
  | ⟨e, _, M, h⟩ => ⟨comp (dQ M) e, fun n => match h n with
    | ⟨f, hl, _, hm, hv⟩ => by
      refine ⟨(compA 0 f).1, (compA 0 f).2, ?_, fun x hx => ?_⟩
      · have h1 : sizeC (compA 0 f).1 <= descB (encA f []).length M := by
          refine Nat.le_trans (size_sumG _) (Nat.le_trans ?_ (desc_len M f hm))
          rw [lenD]
          exact Nat.le_trans (Nat.le_add_right _ (compA 0 f).2) (Nat.le_add_right _ 2)
        refine Nat.le_trans h1 ?_
        rw [<- pe_dQ, pe_comp]
        exact pe_mono _ _ hl _
      · rw [circ_of]
        exact hv x hx⟩

/-- The polynomial (n + 1)^k. -/
def pk : Nat -> PE
  | 0 => .c 1
  | k + 1 => .mul (pk k) (.add .x (.c 1))

theorem pe_pk (n : Nat) : forall k : Nat, pe (pk k) n = (n + 1) ^ k
  | 0 => rfl
  | k + 1 => by
    show pe (pk k) n * (n + 1) = (n + 1) ^ (k + 1)
    rw [pe_pk n k]
    rfl

/-- ACC0 formulas of code length at most (n + 1)^k (fixed polynomial). -/
def InAccDk (k : Nat) (L : List Bool -> Bool) : Prop :=
  Exists fun d : Nat => Exists fun M : Nat => forall n : Nat, Exists fun f : AF =>
    (encA f []).length <= (n + 1) ^ k /\ dpA f <= d /\ modLe M f /\
      forall x : List Bool, x.length = n -> evA (asg x) f = L x

theorem dk_d (k : Nat) (L : List Bool -> Bool) (h : InAccDk k L) : InAccD L :=
  match h with
  | ⟨d, M, h⟩ => ⟨pk k, d, M, fun n => match h n with
    | ⟨f, hl, hd, hm, hv⟩ => ⟨f, by rw [pe_pk]; exact hl, hd, hm, hv⟩⟩

/-- Chain step 8, the goal O0: NP_RM is not contained in P_RM. -/
def O0 : Prop := Not (forall L, InNPrm L -> InPrm L)

/-- Chain step 7: some NP_RM language has no polynomial-size circuits. -/
def S7 : Prop := Exists fun L => InNPrm L /\ Not (InPpoly L)

/-- Chain step 5: some NP_RM language is not in ACC0 (code-length measure). -/
def S5 : Prop := Exists fun L => InNPrm L /\ Not (InAccD L)

/-- The fixed-polynomial form: for every k some NP_RM language has no ACC0 formulas of code length (n+1)^k. -/
def S5f : Prop := forall k : Nat, Exists fun L => InNPrm L /\ Not (InAccDk k L)

theorem o0_of_s7 (h : S7) : O0 := Found.Pnp757.np_sep h

theorem s7_s5 (h : S7) : S5 :=
  match h with
  | ⟨L, h1, h2⟩ => ⟨L, h1, fun h3 => h2 (accD_ppoly L h3)⟩

theorem s5_s5f (h : S5) : S5f :=
  match h with
  | ⟨L, h1, h2⟩ => fun k => ⟨L, h1, fun h3 => h2 (dk_d k L h3)⟩

end Found.Pnp2329
#print axioms Found.Pnp2329.gates_lf
#print axioms Found.Pnp2329.size_sumG
#print axioms Found.Pnp2329.dW
#print axioms Found.Pnp2329.dQ
#print axioms Found.Pnp2329.pe_dQ
#print axioms Found.Pnp2329.InAccD
#print axioms Found.Pnp2329.accD_ppoly
#print axioms Found.Pnp2329.pk
#print axioms Found.Pnp2329.pe_pk
#print axioms Found.Pnp2329.InAccDk
#print axioms Found.Pnp2329.dk_d
#print axioms Found.Pnp2329.O0
#print axioms Found.Pnp2329.S7
#print axioms Found.Pnp2329.S5
#print axioms Found.Pnp2329.S5f
#print axioms Found.Pnp2329.o0_of_s7
#print axioms Found.Pnp2329.s7_s5
#print axioms Found.Pnp2329.s5_s5f
