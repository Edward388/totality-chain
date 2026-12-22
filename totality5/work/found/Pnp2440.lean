/-
  T330 piece 2440. found/Pnp2440 -- one whole layer of LF in polynomial time (item (iv), step (c)).

  layF runs the step gL of Pnp2439 |r| times from the state stL [] r (ctx tab t) and returns the output bits.
  iter_gen: every iterate is again a loop state whose output grows by at most one bit a step and whose rest never
  grows; so the trajectory stays below three times the input length (traj). iter_lay: when |r| = M t and t >= 1,
  any number i >= M of steps leaves the output o ++ layR (tabF tab) t M r and the empty rest, so layF computes one
  layer of the bottom-up evaluation (lay_val). cf_layF: layF is computed on the start states (cf_iterG).
    * gL_gen, iter_gen, iter_fix, iter_lay, RL, layF, lay_val, ar4, traj, cf_layF.
  CIC dependence: none.
-/
import found.Pnp2439
import found.Owf229

namespace Found.Pnp2440

set_option autoImplicit false

open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp9 (pow2)
open Found.Pnp23 (tr)
open Found.Owf37 (tk dp)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext cf_mono IsE IsE2 fE sE fE_enc sE_enc cf_fst cf_id)
open Found.Pnp2435 (tabF)
open Found.Pnp2437 (layR)
open Found.Pnp2439 (ctx stL Rr gL SL pj tkL gL_nil gL_cons cf_gL cf_lenOf tk0)

theorem gL_gen (o r tab : List Bool) (t : Nat) : Exists fun G : List Bool => G.length <= 1 /\
    gL (stL o r (ctx tab t)) = stL (o ++ G) (dp t r) (ctx tab t) := by
  have ⟨p1, p2, p3, _, p5⟩ := pj o r tab t
  refine ⟨tk (tk 1 r).length (Found.Pnp2439.Bit (stL o r (ctx tab t))), Nat.le_trans (tkL _ _) (tkL 1 r), ?_⟩
  show enc (fE (stL o r (ctx tab t)) ++ tk (tk 1 (Rr (stL o r (ctx tab t)))).length (Found.Pnp2439.Bit (stL o r (ctx tab t))))
    (enc (dp (Found.Pnp2439.Tt (stL o r (ctx tab t))).length (Rr (stL o r (ctx tab t)))) (enc (Found.Pnp2439.Cc (stL o r (ctx tab t))) [])) = _
  rw [p1, p2, p3, p5, tr_len]
  rfl

theorem iter_gen (tab : List Bool) (t : Nat) : forall (i : Nat) (o r : List Bool), Exists fun o' => Exists fun r' =>
    iterL gL i (stL o r (ctx tab t)) = stL o' r' (ctx tab t) /\ o'.length <= o.length + i /\ r'.length <= r.length
  | 0, o, r => ⟨o, r, rfl, Nat.le_refl _, Nat.le_refl _⟩
  | i + 1, o, r => by
    obtain ⟨G, hG, e⟩ := gL_gen o r tab t
    obtain ⟨o', r', e2, h1, h2⟩ := iter_gen tab t i (o ++ G) (dp t r)
    refine ⟨o', r', ?_, ?_, Nat.le_trans h2 (Found.Pnp246.dp_len t r)⟩
    · show iterL gL i (gL (stL o r (ctx tab t))) = _
      rw [e]
      exact e2
    · refine Nat.le_trans h1 ?_
      rw [Found.Pnp2398.len_appG]
      show o.length + G.length + i <= o.length + (i + 1)
      rw [Nat.add_assoc, Nat.add_comm G.length i]
      exact Nat.add_le_add_left (Nat.add_le_add_left hG i) _

theorem iter_fix (o tab : List Bool) (t : Nat) : forall i : Nat, iterL gL i (stL o [] (ctx tab t)) = stL o [] (ctx tab t)
  | 0 => rfl
  | i + 1 => by
    show iterL gL i (gL (stL o [] (ctx tab t))) = _
    rw [gL_nil]
    exact iter_fix o tab t i

theorem iter_lay (tab : List Bool) (t : Nat) (ht : 1 <= t) (hT : tab.length = pow2 t) : forall (M : Nat) (o r : List Bool),
    r.length = M * t -> forall i, M <= i ->
      iterL gL i (stL o r (ctx tab t)) = stL (o ++ layR (tabF tab) t M r) [] (ctx tab t)
  | 0, o, r, hr, i, _ => by
    have e : r = [] := by
      cases r with
      | nil => rfl
      | cons _ _ => rw [Nat.zero_mul] at hr; exact Nat.noConfusion hr
    rw [e, iter_fix]
    show stL o [] (ctx tab t) = stL (o ++ []) [] (ctx tab t)
    rw [Found.Owf125.app_nil']
  | _ + 1, _, _, _, 0, hi => absurd hi (Nat.not_succ_le_zero _)
  | M + 1, o, r, hr, i + 1, hi => by
    have hle : t <= r.length := by
      rw [hr, Nat.succ_mul]
      exact Nat.le_add_left t _
    have hd : (dp t r).length = M * t := by
      have a := Found.Pnp2437.len_dp t r hle
      rw [hr, Nat.succ_mul, Nat.add_comm (M * t) t] at a
      exact Found.Pnp2437.add_le_cancel t _ _ (Nat.le_of_eq a) |> fun h1 =>
        Nat.le_antisymm h1 (Found.Pnp2437.add_le_cancel t _ _ (Nat.le_of_eq a.symm))
    show iterL gL i (gL (stL o r (ctx tab t))) = _
    rw [gL_cons o r tab t ht hle hT, iter_lay tab t ht hT M _ (dp t r) hd i (Nat.le_of_succ_le_succ hi)]
    show stL ((o ++ [tabF tab (tk t r)]) ++ layR (tabF tab) t M (dp t r)) [] (ctx tab t) =
      stL (o ++ (tabF tab (tk t r) :: layR (tabF tab) t M (dp t r))) [] (ctx tab t)
    rw [Found.Pnp238.app_assoc']
    rfl

/-- The start states of one layer. -/
def RL (w : List Bool) : Prop :=
  Exists fun r => Exists fun tab => Exists fun t => w = stL [] r (ctx tab t) /\ tab.length = pow2 t

def layF (w : List Bool) : List Bool := fE (iterL gL (Rr w).length w)

theorem lay_val (tab : List Bool) (t M : Nat) (r : List Bool) (ht : 1 <= t) (hT : tab.length = pow2 t)
    (hr : r.length = M * t) : layF (stL [] r (ctx tab t)) = layR (tabF tab) t M r := by
  show fE (iterL gL (Rr (stL [] r (ctx tab t))).length (stL [] r (ctx tab t))) = _
  rw [(pj [] r tab t).2.1]
  have hM : M <= r.length := by
    rw [hr]
    exact Nat.le_trans (Nat.le_of_eq (Nat.mul_one M).symm) (Nat.mul_le_mul_left M ht)
  rw [iter_lay tab t ht hT M [] r hr r.length hM, (pj _ [] tab t).1]
  rfl

theorem ar4 (a b c R : Nat) (ha : a <= R) (hb : b <= R) :
    a + a + 2 + (b + b + 2 + (c + c + 2 + 0)) <= 3 * (0 + 0 + 2 + (R + R + 2 + (c + c + 2 + 0))) + 2 := by
  have e : 3 * (0 + 0 + 2 + (R + R + 2 + (c + c + 2 + 0))) + 2 =
      (R + R + 2) + ((R + R + 2 + (c + c + 2 + 0)) + (R + R + (c + c) + (c + c) + 14)) := by
    lib_nat
  rw [e]
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add ha ha) 2) ?_
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add hb hb) 2) _) ?_
  exact Nat.le_add_right _ _

theorem traj (o' r' r tab : List Bool) (t : Nat) (h1 : o'.length <= r.length) (h2 : r'.length <= r.length) :
    (stL o' r' (ctx tab t)).length <= pe (.add (.mul (.c 3) .x) (.c 2)) (stL [] r (ctx tab t)).length := by
  show (enc o' (enc r' (enc (ctx tab t) []))).length <= 3 * (enc [] (enc r (enc (ctx tab t) []))).length + 2
  rw [enc_len, enc_len, enc_len, enc_len, enc_len, enc_len]
  exact ar4 _ _ _ _ h1 h2

theorem cf_layF : CompF RL layF := by
  have hS : forall z, RL z -> forall i, i < (Rr z).length -> SL (iterL gL i z) /\
      (iterL gL i z).length <= pe (.add (.mul (.c 3) .x) (.c 2)) z.length := by
    intro z hz i hi
    have ⟨r, tab, t, e, hT⟩ := hz
    rw [e]
    rw [e, (pj [] r tab t).2.1] at hi
    obtain ⟨o', r', e2, h1, h2⟩ := iter_gen tab t i [] r
    rw [e2]
    refine ⟨⟨o', r', tab, t, rfl, hT⟩, traj o' r' r tab t ?_ h2⟩
    refine Nat.le_trans h1 ?_
    show 0 + i <= r.length
    rw [Nat.zero_add]
    exact Nat.le_of_lt hi
  have hR2 : forall z, RL z -> IsE2 z := fun z ⟨r, tab, t, e, _⟩ => ⟨[], r, _, e⟩
  have cR : CompF RL Rr := cf_ext RL _ Rr (cf_mono IsE2 RL _ Found.Owf221.cf_snd hR2) (fun _ _ => rfl)
  have cI : CompF RL (fun z => iterL gL (Rr z).length z) :=
    Found.Owf229.cf_iterG RL SL gL (fun z => z) (fun z => tr (Rr z).length) (fun z => (Rr z).length) cf_gL (cf_id RL)
      (cf_lenOf RL Rr cR) (fun _ _ => rfl) _ hS
  exact cf_comp RL IsE _ fE cI cf_fst (fun z hz => by
    have ⟨r, tab, t, e, _⟩ := hz
    obtain ⟨o', r', e2, _, _⟩ := iter_gen tab t (Rr z).length [] r
    rw [e] at e2 ⊢
    rw [e2]
    exact ⟨o', _, rfl⟩)

end Found.Pnp2440

#print axioms Found.Pnp2440.gL_gen
#print axioms Found.Pnp2440.iter_gen
#print axioms Found.Pnp2440.iter_fix
#print axioms Found.Pnp2440.iter_lay
#print axioms Found.Pnp2440.lay_val
#print axioms Found.Pnp2440.ar4
#print axioms Found.Pnp2440.traj
#print axioms Found.Pnp2440.cf_layF
