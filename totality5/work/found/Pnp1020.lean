/-
  T330 piece 1020. found/Pnp1020 -- powers of two in unary and the guarded comparison (route
  (a)-3, toward V0c in P_RM: Q3B of Pnp992 compares |p| and |q| with pow2 m and compares idxB q <
  idxB p only when both lengths are pow2 m; pow2 m in unary is computed by doubling, and the
  comparison loop of Pnp1017 is computed on all pairs, so Q3B equals the test Q3L that uses the
  loop state).

  dblG, cf_pow2: tr (pow2 (m z)) is computed when pow2 (m z) is polynomially bounded. cf_lexG:
  the loop of Pnp1017 without the equal-length condition. Q3L, q3L_eq: Q3B with lexS in place of
  the comparison of indices.
    * dblG, Q3L; iter_dbl, cf_pow2, e6, cf_lexG, q3L_eq.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1017
import found.Pnp992

namespace Found.Pnp1020

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext IsE fE cf_fst fE_enc)
open Found.Pnp775 (idxB)
open Found.Pnp1015 (lexS)
open Found.Pnp1017 (stL gL iterL_lex)

def dblG (y : List Bool) : List Bool := y ++ y

theorem iter_dbl : forall i : Nat, iterL dblG i (tr 1) = tr (pow2 i)
  | 0 => rfl
  | i + 1 => by
    rw [Found.Pnp995.iter_succ', iter_dbl i]
    show tr (pow2 i) ++ tr (pow2 i) = tr (pow2 i + pow2 i)
    exact Found.Owf195.tr_app _ _

theorem cf_pow2 (R : List Bool -> Prop) (m : List Bool -> Nat) (cm : CompF R (fun z => tr (m z))) (B : PE)
    (hb : forall z, R z -> pow2 (m z) <= pe B z.length) : CompF R (fun z => tr (pow2 (m z))) := by
  have cg : CompF (fun _ => True) dblG :=
    Found.Owf274.cf_app2 _ _ _ (Found.Owf219.cf_id _) (Found.Owf219.cf_id _)
  have cI := Found.Owf229.cf_iterG R (fun _ => True) dblG (fun _ => tr 1) (fun z => tr (m z)) m cg
    (Found.Owf274.cf_one R) cm (fun _ _ => rfl) B (fun z hz i hi => by
      refine ⟨True.intro, ?_⟩
      rw [iter_dbl, Found.Owf147.tr_len]
      exact Nat.le_trans (Found.Pnp208.pow2_mono i (m z) (Nat.le_of_lt hi)) (hb z hz))
  exact cf_ext R _ _ cI (fun z _ => (iter_dbl (m z)).symm)

theorem e6 (a b c : Nat) (ha : a <= 2) : a + a + 2 + (b + b + 2 + (c + c + 2 + 0)) <= 2 * b + 2 * c + 12 := by
  have h : a + a <= 4 := Nat.add_le_add ha ha
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right h 2) _) (Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_add_right _ 2))
  show 4 + 2 + (b + b + 2 + (c + c + 2 + 0)) = 2 * b + 2 * c + 10
  lib_nat

theorem cf_lexG (R : List Bool -> Prop) (Q P : List Bool -> List Bool) (cQ : CompF R Q) (cP : CompF R P) (B : PE)
    (hb : forall z, R z -> 2 * (Q z).length + 2 * (P z).length + 12 <= pe B z.length) :
    CompF R (fun z => tr (lexS 0 (Q z) (P z))) := by
  have c0 : CompF R (fun z => stL 0 (Q z) (P z)) :=
    Found.Owf274.cf_cons2 R _ _ (Found.Owf222.cf_nil R)
      (Found.Owf274.cf_cons2 R _ _ cQ (Found.Owf274.cf_cons2 R _ _ cP (Found.Owf222.cf_nil R)))
  have cJ : CompF R (fun z => tr (Q z).length) := cf_comp R (fun _ => True) Q _ cQ (Found.Owf222.cf_len _) (fun _ _ => True.intro)
  have cI := Found.Owf229.cf_iterG R Found.Owf221.IsE3 gL (fun z => stL 0 (Q z) (P z)) (fun z => tr (Q z).length)
    (fun z => (Q z).length) Found.Pnp1017.cf_gL c0 cJ (fun _ _ => rfl) B (fun z hz i hi => by
      obtain ⟨s, q, p, e, _, hq, hp, hs⟩ := iterL_lex (Q z) (P z) i (Nat.le_of_lt hi)
      rw [e]
      refine ⟨Found.Pnp1017.isE3_stL s q p, ?_⟩
      have hq' : q.length <= (Q z).length := by rw [← hq]; exact Nat.le_add_right _ _
      refine Nat.le_trans ?_ (hb z hz)
      rw [Found.Pnp1017.stL_len]
      refine Nat.le_trans ?_ (e6 s (Q z).length (P z).length hs)
      exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hq' hq') (Nat.le_refl 2))
        (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hp hp) 2) 0)) _)
  refine cf_ext R _ _ (cf_comp R IsE _ fE cI cf_fst (fun z _ => ?_)) (fun z _ => ?_)
  · obtain ⟨s, q, p, e, _, _, _, _⟩ := iterL_lex (Q z) (P z) (Q z).length (Nat.le_refl _)
    rw [e]
    exact ⟨_, _, rfl⟩
  · obtain ⟨s, q, p, e, hv, hq, _, _⟩ := iterL_lex (Q z) (P z) (Q z).length (Nat.le_refl _)
    show tr (lexS 0 (Q z) (P z)) = fE (iterL gL (Q z).length (stL 0 (Q z) (P z)))
    rw [e]
    cases q with
    | nil =>
      show tr (lexS 0 (Q z) (P z)) = fE (enc (tr s) (enc [] (enc p [])))
      rw [fE_enc, ← hv]
      rfl
    | cons b q' =>
      have h2 : 0 + (Q z).length < (q'.length + 1) + (Q z).length := Nat.add_lt_add_right (Nat.succ_pos q'.length) _
      rw [Nat.zero_add] at h2
      have h3 : (q'.length + 1) + (Q z).length = (Q z).length := hq
      rw [h3] at h2
      exact absurd h2 (Nat.lt_irrefl _)

def Q3L (m L : Nat) (p q d' d : List Bool) : Bool :=
  Nat.beq p.length (pow2 m) &&
    (Found.Pnp920.imp (Nat.ble d'.length L) (!(Found.Pnp17.eqL (Found.Pnp989.tabZ m d') p)) &&
      Found.Pnp920.imp (Nat.beq q.length (pow2 m)) (Found.Pnp920.imp (Nat.beq (lexS 0 q p) 1)
        (Nat.ble d.length L && Found.Pnp17.eqL (Found.Pnp989.tabZ m d) q)))

theorem q3L_eq (m L : Nat) (p q d' d : List Bool) : Q3L m L p q d' d = Found.Pnp992.Q3B m L p q d' d := by
  unfold Q3L Found.Pnp992.Q3B
  cases ep : Nat.beq p.length (pow2 m) with
  | false => rfl
  | true =>
    cases eq : Nat.beq q.length (pow2 m) with
    | false => rfl
    | true =>
      have hl : q.length = p.length :=
        (Nat.eq_of_beq_eq_true eq).trans (Nat.eq_of_beq_eq_true ep).symm
      show (true && (_ && Found.Pnp920.imp true (Found.Pnp920.imp (Nat.beq (lexS 0 q p) 1) _))) =
        (true && (_ && Found.Pnp920.imp true (Found.Pnp920.imp (Nat.blt (idxB q) (idxB p)) _)))
      rw [Found.Pnp1015.lex_val q p hl]

end Found.Pnp1020

#print axioms Found.Pnp1020.iter_dbl
#print axioms Found.Pnp1020.cf_pow2
#print axioms Found.Pnp1020.e6
#print axioms Found.Pnp1020.cf_lexG
#print axioms Found.Pnp1020.q3L_eq
