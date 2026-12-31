/-
  lib/acc/AccTypeWires.lean — T46 shared library, P vs NP cell 5' (round 1255, wire bound with large-gate weight types).
  type_wires: a depth-2 circuit of standard MOD_6 gates, large gates LG (any weights) followed by gates G, top
  reading the number of gates on modulo 6, computing the second count bit on n inputs. For a list l of distinct
  positions below n, every gate of G reading at most D of them, all weight vectors over LG among T types, and any t:
  |l| (t + 1) <= T * 10 (t D + 2) (t + 1) + (wires of G into l). Choosing t near sqrt(W / (T D)) gives
  W >= c n^2 / (T D). Pieces: tyOf, att, beqL, anyB, pigeon (classes cover l), sumCnt_le, type_pairs per class.
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccTypePair
import lib.acc.AccConfDeg
namespace LibAccTypeWires
open LibMod (md)
open LibAccXm6W (cntGW)
open LibAccSqAdd (setB wAt)
open LibAccE2Polar (e2)
open LibAccTypeL (gatesOf HdW)
open LibAccTypePair (Good type_pairs)
open LibAccIndepGreedy (cf cnt filt AllP sumDeg FanL allP_filt allP_filt_f allP_and allP_mono cnt_filt_le)
open LibAccConfDeg (hiF lo markov len_lo lo_conf)

/-- Weight vector of position p over the large gates. -/
def tyOf : List (List Nat × Nat) → Nat → List Nat
  | [], _ => []
  | (ws, _) :: LG, p => wAt ws p :: tyOf LG p

/-- Large gates with the common weights τ attached. -/
def att : List (List Nat × Nat) → List Nat → List (List Nat × Nat × Nat)
  | [], _ => []
  | (ws, c) :: LG, [] => (ws, c, 0) :: att LG []
  | (ws, c) :: LG, w :: τ => (ws, c, w) :: att LG τ

def beqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: s, b :: t => Nat.beq a b && beqL s t
  | [], _ :: _ => false
  | _ :: _, [] => false

/-- Some type of Ty equals σ. -/
def anyB : List (List Nat) → List Nat → Bool
  | [], _ => false
  | τ :: Ty, σ => beqL σ τ || anyB Ty σ

def cls (LG : List (List Nat × Nat)) (τ : List Nat) (p : Nat) : Bool := beqL (tyOf LG p) τ

def sumCnt (LG : List (List Nat × Nat)) : List (List Nat) → List Nat → Nat
  | [], _ => 0
  | τ :: Ty, l => cnt (cls LG τ) l + sumCnt LG Ty l

theorem gates_att : ∀ (LG : List (List Nat × Nat)) (τ : List Nat), gatesOf (att LG τ) = LG
  | [], _ => rfl
  | (ws, c) :: LG, [] => congrArg (List.cons (ws, c)) (gates_att LG [])
  | (ws, c) :: LG, _ :: τ => congrArg (List.cons (ws, c)) (gates_att LG τ)

theorem beqL_eq : ∀ (s t : List Nat), beqL s t = true → s = t
  | [], [], _ => rfl
  | a :: s, b :: t, h => by
    have h1 : Nat.beq a b = true := by
      cases hb : Nat.beq a b
      · rw [show beqL (a :: s) (b :: t) = (Nat.beq a b && beqL s t) from rfl, hb] at h; exact Bool.noConfusion h
      · rfl
    have h2 : beqL s t = true := by
      rw [show beqL (a :: s) (b :: t) = (Nat.beq a b && beqL s t) from rfl, h1] at h; exact h
    rw [LibMod.beq_true h1, beqL_eq s t h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem hdw_att (p : Nat) : ∀ LG : List (List Nat × Nat), HdW (att LG (tyOf LG p)) p
  | [] => trivial
  | (_, _) :: LG => ⟨rfl, hdw_att p LG⟩

theorem len_filt_cnt (f : Nat → Bool) : ∀ l : List Nat, (filt f l).length = cnt f l
  | [] => rfl
  | q :: l => by
    unfold filt
    show (cond (f q) (q :: filt f l) (filt f l)).length = cond (f q) (cnt f l + 1) (cnt f l)
    cases f q
    · exact len_filt_cnt f l
    · exact congrArg Nat.succ (len_filt_cnt f l)

theorem sumCnt_cons (LG : List (List Nat × Nat)) (p : Nat) (l : List Nat) : ∀ Ty : List (List Nat),
    anyB Ty (tyOf LG p) = true → sumCnt LG Ty l + 1 ≤ sumCnt LG Ty (p :: l)
  | [], h => Bool.noConfusion h
  | τ :: Ty, h => by
    show cnt (cls LG τ) l + sumCnt LG Ty l + 1 ≤ cond (cls LG τ p) (cnt (cls LG τ) l + 1) (cnt (cls LG τ) l) +
      sumCnt LG Ty (p :: l)
    have mono : sumCnt LG Ty l ≤ sumCnt LG Ty (p :: l) := mono_s Ty
    cases hc : cls LG τ p
    · have h' : anyB Ty (tyOf LG p) = true := by
        rw [show anyB (τ :: Ty) (tyOf LG p) = (beqL (tyOf LG p) τ || anyB Ty (tyOf LG p)) from rfl,
          show beqL (tyOf LG p) τ = cls LG τ p from rfl, hc] at h; exact h
      have := sumCnt_cons LG p l Ty h'
      show cnt (cls LG τ) l + sumCnt LG Ty l + 1 ≤ cnt (cls LG τ) l + sumCnt LG Ty (p :: l)
      exact Nat.add_le_add_left this _
    · show cnt (cls LG τ) l + sumCnt LG Ty l + 1 ≤ cnt (cls LG τ) l + 1 + sumCnt LG Ty (p :: l)
      rw [Nat.add_right_comm]
      exact Nat.add_le_add_left mono _
where
  mono_s : ∀ Ty : List (List Nat), sumCnt LG Ty l ≤ sumCnt LG Ty (p :: l)
    | [] => Nat.le_refl 0
    | τ :: Ty => by
      show cnt (cls LG τ) l + sumCnt LG Ty l ≤ cond (cls LG τ p) (cnt (cls LG τ) l + 1) (cnt (cls LG τ) l) +
        sumCnt LG Ty (p :: l)
      cases cls LG τ p
      · exact Nat.add_le_add_left (mono_s Ty) _
      · exact Nat.add_le_add (Nat.le_succ _) (mono_s Ty)

theorem pigeon (LG : List (List Nat × Nat)) (Ty : List (List Nat)) : ∀ l : List Nat,
    AllP (fun p => anyB Ty (tyOf LG p) = true) l → l.length ≤ sumCnt LG Ty l
  | [], _ => Nat.zero_le _
  | p :: l, h => Nat.le_trans (Nat.succ_le_succ (pigeon LG Ty l h.2)) (sumCnt_cons LG p l Ty h.1)

theorem sumCnt_le (LG : List (List Nat × Nat)) (l : List Nat) (M : Nat) : ∀ Ty : List (List Nat),
    (∀ τ, cnt (cls LG τ) l ≤ M) → sumCnt LG Ty l ≤ Ty.length * M
  | [], _ => Nat.le_of_eq (Nat.zero_mul M).symm
  | τ :: Ty, h => by
    show cnt (cls LG τ) l + sumCnt LG Ty l ≤ (Ty.length + 1) * M
    rw [Nat.succ_mul, Nat.add_comm (Ty.length * M) M]
    exact Nat.add_le_add (h τ) (sumCnt_le LG l M Ty h)

theorem setB_rep : ∀ (n p : Nat), setB (List.replicate n false) p false = List.replicate n false
  | 0, _ => rfl
  | _ + 1, 0 => rfl
  | n + 1, p + 1 => congrArg (List.cons false) (setB_rep n p)

theorem len_rep : ∀ n : Nat, (List.replicate n false).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (len_rep n)

theorem add_mul_l (a b c : Nat) : (a + b) * c = a * c + b * c := by
  induction c with
  | zero => rfl
  | succ c ih => rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_succ, ih]; lib_nat

/-- **type_wires.** A depth-2 circuit of standard MOD_6 gates: large gates LG (any weights) followed by gates G,
    top reading the number of gates on modulo 6, computing the second count bit on n inputs. Let l list positions
    below n, each once, every gate of G reading at most D of them, and every weight vector over LG among the T types
    Ty. Then for every t: |l| (t + 1) <= T * 10 (t D + 2) * (t + 1) + (wires of G into l). -/
theorem type_wires (n : Nat) (LG G : List (List Nat × Nat)) (ψ : Nat → Bool)
    (hc : ∀ x : List Bool, x.length = n → ψ (md 6 (cntGW (LG ++ G) x)) = e2 x)
    (D t : Nat) (Ty : List (List Nat)) (l : List Nat) (hl : AllP (fun p => p < n) l)
    (hu : AllP (fun p => cnt (fun q => Nat.beq q p) l ≤ 1) l) (hF : FanL D l G)
    (hT : AllP (fun p => anyB Ty (tyOf LG p) = true) l) :
    l.length * (t + 1) ≤ Ty.length * (10 * (t * D + 2)) * (t + 1) + sumDeg G l := by
  have hlo := len_lo G t l
  have hm := markov G t l
  have hconf := lo_conf G D t l hF hu
  have hcls : ∀ τ, cnt (cls LG τ) (lo G t l) ≤ 10 * (t * D + 2) := fun τ => by
    rw [← len_filt_cnt]
    have hg : AllP (Good (att LG τ) (List.replicate n false) n) (filt (cls LG τ) (lo G t l)) := by
      refine allP_mono (fun p hp => ?_) _ (allP_and _ (allP_filt_f (cls LG τ) (lo G t l))
        (allP_filt _ _ (allP_filt _ l hl)))
      refine ⟨setB_rep n p, hp.2, ?_⟩
      rw [← beqL_eq _ _ hp.1]; exact hdw_att p LG
    have hK : AllP (fun p => cnt (cf G p) (filt (cls LG τ) (lo G t l)) ≤ 1 + t * D) (filt (cls LG τ) (lo G t l)) :=
      allP_filt _ _ (allP_mono (fun p hp => Nat.le_trans (cnt_filt_le _ _ _) hp) _ hconf)
    have := type_pairs n (att LG τ) G ψ (by rw [gates_att]; exact hc) (List.replicate n false) (len_rep n)
      (1 + t * D) _ hg hK
    rw [show 1 + t * D + 1 = t * D + 2 by lib_nat] at this
    exact this
  have hpg := pigeon LG Ty (lo G t l) (allP_filt _ l hT)
  have hlo2 : (lo G t l).length ≤ Ty.length * (10 * (t * D + 2)) :=
    Nat.le_trans hpg (sumCnt_le LG (lo G t l) _ Ty hcls)
  rw [← hlo, add_mul_l]
  exact Nat.add_le_add (Nat.mul_le_mul_right (t + 1) hlo2) hm

end LibAccTypeWires

#print axioms LibAccTypeWires.gates_att
#print axioms LibAccTypeWires.beqL_eq
#print axioms LibAccTypeWires.hdw_att
#print axioms LibAccTypeWires.len_filt_cnt
#print axioms LibAccTypeWires.sumCnt_cons
#print axioms LibAccTypeWires.pigeon
#print axioms LibAccTypeWires.sumCnt_le
#print axioms LibAccTypeWires.setB_rep
#print axioms LibAccTypeWires.len_rep
#print axioms LibAccTypeWires.add_mul_l
#print axioms LibAccTypeWires.type_wires
