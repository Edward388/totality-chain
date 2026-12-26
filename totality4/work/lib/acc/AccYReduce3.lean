/-
  lib/acc/AccYReduce3.lean — T46 shared library (round 1464): the degree reduction of Smolensky's argument. Let p be
  an F_3 polynomial of degree <= d (term list, monomials of length n) and K with n <= 2K. For every function f there
  is a polynomial T of degree <= K + d such that T(x) = f(x) at every 0/1 point x where p(x) = parity(x) (reduce_on).
  Write f = sum_U c(U) y_U (AccYInterp3.interp_y); keep y_U when |U| <= K, and replace it by (1 + p) y_{comp U}
  when |U| > K (AccYBasis3.yv_flip), which has degree <= d + (n - |U|) <= d + K.
    leB, leB_le, leB_gt, scaleT, catU, onePlus, piece, tv_piece, piece_len, piece_deg, reduce_on
  Lean 4 core only, proofs by hand, no axioms.
-/
import lib.acc.AccYInterp3

namespace LibAccYReduce3
open LibAccAnf LibAccAnf3 LibAccAnfGates LibAccAnfIvl LibAccAnfOr LibAccAnfMod3 LibAccAnfLit3 LibAccAnfDeg3 LibAccOrApxPoly3
  LibAccYBasis3 LibAccYInterp3

def leB : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => leB a b

theorem leB_le : ∀ a b : Nat, leB a b = true → a ≤ b
  | 0, _, _ => Nat.zero_le _
  | _ + 1, 0, h => Bool.noConfusion h
  | a + 1, b + 1, h => Nat.succ_le_succ (leB_le a b h)

theorem leB_gt : ∀ a b : Nat, leB a b = false → b < a
  | 0, _, h => Bool.noConfusion h
  | _ + 1, 0, _ => Nat.succ_pos _
  | a + 1, b + 1, h => Nat.succ_lt_succ (leB_gt a b h)

def scaleT (a : Z3) : List Tm → List Tm
  | [] => []
  | s :: T => (mul3 a s.1, s.2) :: scaleT a T

theorem tv_scaleT (a : Z3) (x : List Bool) : ∀ T : List Tm, tv x (scaleT a T) = mul3 a (tv x T)
  | [] => by cases a <;> rfl
  | s :: T => by
    show add3 (mul3 (mul3 a s.1) (b3 (leL s.2 x))) (tv x (scaleT a T)) = mul3 a (add3 (mul3 s.1 (b3 (leL s.2 x))) (tv x T))
    rw [tv_scaleT a x T]
    cases a <;> cases s.1 <;> cases leL s.2 x <;> cases tv x T <;> rfl

theorem scaleT_mem (a : Z3) (Q : List Bool → Prop) : ∀ T : List Tm, (∀ s, s ∈ T → Q s.2) → ∀ s, s ∈ scaleT a T → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | u :: T, hT, s, h => by
    cases h with
    | head => exact hT u (List.Mem.head T)
    | tail _ h' => exact scaleT_mem a Q T (fun v hv => hT v (List.Mem.tail u hv)) s h'

def catU (F : List Bool → List Tm) : List (List Bool) → List Tm
  | [] => []
  | U :: A => F U ++ catU F A

theorem tv_catU (x : List Bool) (F : List Bool → List Tm) : ∀ A : List (List Bool),
    tv x (catU F A) = sumZ (fun U => tv x (F U)) A
  | [] => rfl
  | U :: A => by
    show tv x (F U ++ catU F A) = add3 (tv x (F U)) (sumZ (fun U => tv x (F U)) A)
    rw [tv_app, tv_catU x F A]

theorem catU_mem (F : List Bool → List Tm) (Q : List Bool → Prop) : ∀ A : List (List Bool),
    (∀ U, U ∈ A → ∀ s, s ∈ F U → Q s.2) → ∀ s, s ∈ catU F A → Q s.2
  | [], _, _, h => absurd h List.not_mem_nil
  | U :: A, hA, s, h => by
    cases memT_app_inv s _ _ h with
    | inl h1 => exact hA U (List.Mem.head A) s h1
    | inr h1 => exact catU_mem F Q A (fun V hV => hA V (List.Mem.tail U hV)) s h1

def onePlus (n : Nat) (p : List Tm) : List Tm := oneT n ++ p

theorem tv_onePlus (x : List Bool) (p : List Tm) : tv x (onePlus x.length p) = add3 .z1 (tv x p) := by
  show tv x ([(Z3.z1, zeroV x.length)] ++ p) = _
  rw [tv_app]
  show add3 (add3 (mul3 .z1 (b3 (leL (zeroV x.length) x))) .z0) (tv x p) = _
  rw [le_zeroV]; rfl

def pieceB (n : Nat) (p : List Tm) (U : List Bool) : Bool → List Tm
  | true => yP U
  | false => pairsT (yP (comp U)) (onePlus n p)

def piece (n K : Nat) (p : List Tm) (U : List Bool) : List Tm := pieceB n p U (leB (ones U) K)

theorem tv_piece (K : Nat) (p : List Tm) (U x : List Bool) (hp : ∀ s, s ∈ p → s.2.length = x.length)
    (hU : U.length = x.length) (hpar : tv x p = b3 (parL x)) : tv x (piece x.length K p U) = yv U x := by
  show tv x (pieceB x.length p U (leB (ones U) K)) = yv U x
  cases leB (ones U) K with
  | true => exact tv_yP U x hU
  | false =>
    show tv x (pairsT (yP (comp U)) (onePlus x.length p)) = yv U x
    have hc : U.length = (comp U).length := (len_comp U).symm
    have h1 : ∀ s, s ∈ yP (comp U) → s.2.length = x.length := fun s hs => (yP_len (comp U) s hs).trans (hc.symm.trans hU)
    have h2 : ∀ s, s ∈ onePlus x.length p → s.2.length = x.length := fun s hs => by
      cases memT_app_inv s _ _ hs with
      | inl h' =>
        cases h' with
        | head => exact len_zeroV _
        | tail _ h'' => exact absurd h'' List.not_mem_nil
      | inr h' => exact hp s h'
    rw [tv_pairsT x _ h1 _ h2, tv_onePlus, hpar, tv_yP (comp U) x (hc.symm.trans hU), yv_flip U x hU]

theorem piece_len (n K : Nat) (p : List Tm) (hp : ∀ s, s ∈ p → s.2.length = n) (U : List Bool) (hU : U.length = n) :
    ∀ s, s ∈ piece n K p U → s.2.length = n := by
  show ∀ s, s ∈ pieceB n p U (leB (ones U) K) → s.2.length = n
  cases leB (ones U) K with
  | true => exact fun s hs => (yP_len U s hs).trans hU
  | false =>
    have h1 : ∀ s, s ∈ yP (comp U) → s.2.length = n := fun s hs => (yP_len (comp U) s hs).trans ((len_comp U).trans hU)
    have h2 : ∀ s, s ∈ onePlus n p → s.2.length = n := fun s hs => by
      cases memT_app_inv s _ _ hs with
      | inl h' =>
        cases h' with
        | head => exact len_zeroV _
        | tail _ h'' => exact absurd h'' List.not_mem_nil
      | inr h' => exact hp s h'
    exact pairsT_len n _ h1 _ h2

theorem comp_small (U : List Bool) (K : Nat) (hK : U.length ≤ K + K) (h : K < ones U) : ones (comp U) ≤ K := by
  have e := ones_comp U
  cases Nat.lt_or_ge K (ones (comp U)) with
  | inr h' => exact h'
  | inl h' =>
    have := Nat.add_lt_add h h'
    rw [e] at this
    exact absurd (Nat.lt_of_lt_of_le this hK) (Nat.lt_irrefl _)

theorem piece_deg (n K d : Nat) (hK : n ≤ K + K) (p : List Tm) (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (U : List Bool)
    (hU : U.length = n) : ∀ s, s ∈ piece n K p U → ones s.2 ≤ K + d := by
  show ∀ s, s ∈ pieceB n p U (leB (ones U) K) → ones s.2 ≤ K + d
  cases hb : leB (ones U) K with
  | true => exact fun s hs => Nat.le_trans (yP_deg U s hs) (Nat.le_trans (leB_le _ _ hb) (Nat.le_add_right K d))
  | false =>
    have hc := comp_small U K (hU ▸ hK) (leB_gt _ _ hb)
    have h1 : ∀ s, s ∈ yP (comp U) → ones s.2 ≤ K := fun s hs => Nat.le_trans (yP_deg (comp U) s hs) hc
    have h2 : ∀ s, s ∈ onePlus n p → ones s.2 ≤ d := fun s hs => by
      cases memT_app_inv s _ _ hs with
      | inl h' =>
        cases h' with
        | head => show ones (zeroV n) ≤ d; rw [ones_zeroV]; exact Nat.zero_le d
        | tail _ h'' => exact absurd h'' List.not_mem_nil
      | inr h' => exact hpd s h'
    intro s hs
    have := pairsT_deg d K _ h1 _ h2 s hs
    rw [Nat.add_comm d K] at this
    exact this

/-- **degree reduction on the points where p equals parity.** -/
theorem reduce_on (n K d : Nat) (hK : n ≤ K + K) (p : List Tm) (hpl : ∀ s, s ∈ p → s.2.length = n)
    (hpd : ∀ s, s ∈ p → ones s.2 ≤ d) (f : List Bool → Z3) : Exists fun T : List Tm =>
    (∀ s, s ∈ T → s.2.length = n) ∧ (∀ s, s ∈ T → ones s.2 ≤ K + d) ∧
    ∀ x : List Bool, x.length = n → tv x p = b3 (parL x) → tv x T = f x := by
  obtain ⟨c, hc⟩ := interp_y n f
  refine ⟨catU (fun U => scaleT (c U) (piece n K p U)) (allV n),
    catU_mem _ (fun m => m.length = n) (allV n) (fun U hU => scaleT_mem (c U) (fun m => m.length = n) _ (piece_len n K p hpl U (len_mem_all n U hU))),
    catU_mem _ (fun m => ones m ≤ K + d) (allV n) (fun U hU => scaleT_mem (c U) (fun m => ones m ≤ K + d) _ (piece_deg n K d hK p hpd U (len_mem_all n U hU))),
    fun x hx hpar => ?_⟩
  rw [tv_catU, hc x hx]
  unfold sY
  have g : ∀ A : List (List Bool), (∀ U, U ∈ A → U.length = n) →
      sumZ (fun U => tv x (scaleT (c U) (piece n K p U))) A = sumZ (fun U => mul3 (c U) (yv U x)) A := by
    intro A
    induction A with
    | nil => intro _; rfl
    | cons U A ih =>
      intro hA
      show add3 (tv x (scaleT (c U) (piece n K p U))) _ = add3 (mul3 (c U) (yv U x)) _
      rw [ih (fun V hV => hA V (List.Mem.tail U hV)), tv_scaleT, ← hx,
        tv_piece K p U x (fun s hs => (hpl s hs).trans hx.symm) ((hA U (List.Mem.head A)).trans hx.symm) hpar]
  exact g (allV n) (fun U hU => len_mem_all n U hU)

end LibAccYReduce3

#print axioms LibAccYReduce3.leB_le
#print axioms LibAccYReduce3.leB_gt
#print axioms LibAccYReduce3.tv_scaleT
#print axioms LibAccYReduce3.scaleT_mem
#print axioms LibAccYReduce3.tv_catU
#print axioms LibAccYReduce3.catU_mem
#print axioms LibAccYReduce3.tv_onePlus
#print axioms LibAccYReduce3.tv_piece
#print axioms LibAccYReduce3.piece_len
#print axioms LibAccYReduce3.comp_small
#print axioms LibAccYReduce3.piece_deg
#print axioms LibAccYReduce3.reduce_on
