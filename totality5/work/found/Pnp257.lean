/-
  T330 piece 257. found/Pnp257 -- the lenient interpreter with a step count (route W, W3 step
  U4 (d)).

  stepSL puts the (arbitrary) code string back after a lenient step. Iterating it t times on
  enc (1^t) (enc (1^pc) (enc c (encR rs))) with |c| < |rs| is computed: along the run the counter
  stays below max(pc, |c|) + i and the coded register list grows by at most 2 per step, so every
  intermediate state is at most twice as long as the input. On a program code, along a run of
  Pnp239.runD that keeps pc <= |P|, the lenient iteration is the coded run.
    * stepSL, stepSL_z, iter_shape;
    * regOf, reg_lt, len_step;
    * RL, runL, cf_runL, runL_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp256
import found.Pnp252

namespace Found.Pnp257

open Found.Pnp3 (PE pe)
open Found.Pnp20 (Ins nthI)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf140 (enc_len)
open Found.Owf147 (tr_len)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF IsE fE sE fE_enc sE_enc cf_fst cf_drop cf_mono cf_comp)
open Found.Owf229 (cf_iterG)
open Found.Owf274 (cf_cons2)
open Found.Pnp238 (encI encP)
open Found.Pnp239 (St nthR updL popD execD stepD runD)
open Found.Pnp243 (encR)
open Found.Pnp245 (len_updL)
open Found.Pnp246 (SE pE se_vals)
open Found.Pnp249 (stepE stepS stepS_val)
open Found.Pnp255 (SL sl_vals stepL stepL_eq cf_stepL cf_pL)
open Found.Pnp256 (Shape zS shape_step)

def stepSL (z : List Bool) : List Bool := enc (fE (stepL z)) (enc (pE z) (sE (stepL z)))

theorem stepSL_z (pc : Nat) (c : List Bool) (rs : List (List Bool)) (hl : c.length < rs.length) :
    Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
      stepSL (zS pc c rs) = zS pc' c rs' /\ (pc' <= pc + 1 \/ pc' <= c.length) /\ rs'.length = rs.length /\
      (encR rs').length <= (encR rs).length + 2 := by
  have ⟨pc', rs', he, h1, h2, h3⟩ := shape_step pc c rs hl
  refine Exists.intro pc' (Exists.intro rs' (And.intro ?_ (And.intro h1 (And.intro h2 h3))))
  have hp : pE (zS pc c rs) = c := (sl_vals pc c rs).2.1
  show enc (fE (stepL (zS pc c rs))) (enc (pE (zS pc c rs)) (sE (stepL (zS pc c rs)))) = _
  rw [he, fE_enc, sE_enc, hp]
  rfl

theorem iter_shape (c : List Bool) : forall (i M pc : Nat) (rs : List (List Bool)),
    pc <= M -> c.length <= M -> c.length < rs.length ->
    Exists fun pc' : Nat => Exists fun rs' : List (List Bool) =>
      iterL stepSL i (zS pc c rs) = zS pc' c rs' /\ pc' <= M + i /\ rs'.length = rs.length /\
      (encR rs').length <= (encR rs).length + (i + i)
  | 0, _, pc, rs, hp, _, _ => Exists.intro pc (Exists.intro rs (And.intro rfl (And.intro hp (And.intro rfl (Nat.le_refl _)))))
  | i + 1, M, pc, rs, hp, hc, hl => by
    have ⟨pc1, rs1, he, h1, h2, h3⟩ := stepSL_z pc c rs hl
    have hp1 : pc1 <= M + 1 := by
      cases h1 with
      | inl h => exact Nat.le_trans h (Nat.succ_le_succ hp)
      | inr h => exact Nat.le_trans h (Nat.le_trans hc (Nat.le_succ _))
    have hl1 : c.length < rs1.length := by rw [h2]; exact hl
    have ⟨pc', rs', he', h1', h2', h3'⟩ := iter_shape c i (M + 1) pc1 rs1 hp1 (Nat.le_trans hc (Nat.le_succ _)) hl1
    refine Exists.intro pc' (Exists.intro rs' (And.intro ?_ (And.intro ?_ (And.intro (h2'.trans h2) ?_))))
    · show iterL stepSL i (stepSL (zS pc c rs)) = _
      rw [he]; exact he'
    · rw [Nat.succ_add] at h1'; exact h1'
    · refine Nat.le_trans h3' (Nat.le_trans (Nat.add_le_add_right h3 _) (Nat.le_of_eq ?_))
      have g : forall a i : Nat, a + 2 + (i + i) = a + ((i + 1) + (i + 1)) := fun a i => by lib_nat
      exact g _ _

/-- The register an instruction names (0 for a jump). -/
def regOf : Ins -> Nat
  | .push r _ => r
  | .pop r _ _ _ => r
  | .jmp _ => 0

theorem reg_lt (P : List Ins) (pc : Nat) (i : Ins) (hn : nthI P pc = some i) : regOf i < (encP P).length := by
  have hc := Found.Pnp252.nth_code P pc i hn
  have h1 : (encI i).length <= (encP P).length := hc
  cases i with
  | push r b =>
    refine Nat.lt_of_lt_of_le (Found.Pnp252.unC_len r) (Nat.le_trans ?_ h1)
    show (Found.Pnp238.unC r).length <= (false :: false :: (Found.Pnp238.unC r ++ [b])).length
    exact Nat.le_trans (Found.Pnp252.le_app_l _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | pop r e z o =>
    refine Nat.lt_of_lt_of_le (Found.Pnp252.unC_len r) (Nat.le_trans ?_ h1)
    show (Found.Pnp238.unC r).length <=
      (false :: true :: (Found.Pnp238.unC r ++ (Found.Pnp238.unC e ++ (Found.Pnp238.unC z ++ Found.Pnp238.unC o)))).length
    exact Nat.le_trans (Found.Pnp252.le_app_l _ _) (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _))
  | jmp l =>
    have h2 : 1 <= (encI (Ins.jmp l)).length := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.le_trans h2 h1

theorem len_step (P : List Ins) (s : St) (hl : (encP P).length < s.2.length) :
    (stepD P s).2.length = s.2.length := by
  cases s with
  | mk pc rs =>
    show (execD (pc, rs) (nthI P pc)).2.length = rs.length
    cases hn : nthI P pc with
    | none => rfl
    | some i =>
      have hr := Nat.lt_trans (reg_lt P pc i hn) hl
      cases i with
      | push r b => exact len_updL rs r _ hr
      | pop r e z o =>
        show (popD rs r e z o (nthR rs r)).2.length = rs.length
        cases nthR rs r with
        | nil => rfl
        | cons b t =>
          cases b with
          | false => exact len_updL rs r t hr
          | true => exact len_updL rs r t hr
      | jmp l => rfl

theorem stepSL_SE (pc : Nat) (P : List Ins) (rs : List (List Bool)) (h : pc <= P.length) :
    stepSL (SE pc P rs) = stepS (SE pc P rs) := by
  show enc (fE (stepL (SE pc P rs))) (enc (pE (SE pc P rs)) (sE (stepL (SE pc P rs)))) =
    enc (fE (stepE (SE pc P rs))) (enc (pE (SE pc P rs)) (sE (stepE (SE pc P rs))))
  rw [stepL_eq pc P rs h]

theorem runL_SE (P : List Ins) : forall (i : Nat) (s : St), (encP P).length < s.2.length ->
    (forall j, j < i -> (runD P j s).1 <= P.length) ->
    iterL stepSL i (SE s.1 P s.2) = SE (runD P i s).1 P (runD P i s).2
  | 0, _, _, _ => rfl
  | i + 1, s, hl, hs => by
    have h0 : s.1 <= P.length := hs 0 (Nat.zero_lt_succ i)
    show iterL stepSL i (stepSL (SE s.1 P s.2)) = SE (runD P i (stepD P s)).1 P (runD P i (stepD P s)).2
    rw [stepSL_SE s.1 P s.2 h0, stepS_val s.1 P s.2 h0 hl]
    have hl' : (encP P).length < (stepD P s).2.length := by rw [len_step P s hl]; exact hl
    exact runL_SE P i (stepD P s) hl' (fun j hj => hs (j + 1) (Nat.succ_lt_succ hj))

def RL (w : List Bool) : Prop :=
  Exists fun t : Nat => Exists fun pc : Nat => Exists fun c : List Bool => Exists fun rs : List (List Bool) =>
    c.length < rs.length /\ w = enc (tr t) (zS pc c rs)

def runL (w : List Bool) : List Bool := iterL stepSL (fE w).length (sE w)

theorem runL_val (t : Nat) (z : List Bool) : runL (enc (tr t) z) = iterL stepSL t z := by
  show iterL stepSL (fE (enc (tr t) z)).length (sE (enc (tr t) z)) = _
  rw [fE_enc, sE_enc, tr_len]

theorem rl_isE (w : List Bool) (h : RL w) : IsE w :=
  match h with
  | Exists.intro t (Exists.intro _ (Exists.intro _ (Exists.intro _ hr))) => Exists.intro (tr t) (Exists.intro _ hr.2)

theorem sl_step_isE (z : List Bool) (h : SL z) : IsE (stepL z) :=
  match h with
  | Exists.intro pc (Exists.intro c (Exists.intro rs hr)) => by
    have ⟨pc', rs', he, _⟩ := shape_step pc c rs hr.1
    have e : stepL z = stepL (zS pc c rs) := by rw [hr.2]; rfl
    rw [e, he]
    exact Exists.intro _ (Exists.intro _ rfl)

theorem cf_stepSL : CompF SL stepSL := by
  have c1 : CompF SL (fun z => fE (stepL z)) := cf_comp SL IsE stepL fE cf_stepL cf_fst sl_step_isE
  have c2 : CompF SL (fun z => sE (stepL z)) := cf_comp SL IsE stepL sE cf_stepL cf_drop sl_step_isE
  exact cf_cons2 SL _ _ c1 (cf_cons2 SL pE _ cf_pL c2)

theorem zS_len (pc : Nat) (c : List Bool) (rs : List (List Bool)) :
    (zS pc c rs).length = pc + pc + 2 + (c.length + c.length + 2 + (encR rs).length) := by
  show (enc (tr pc) (enc c (encR rs))).length = _
  rw [enc_len, enc_len, tr_len]

theorem gapL (pc c L t : Nat) : 2 * (t + t + 2 + (pc + pc + 2 + (c + c + 2 + L))) =
    ((pc + c + t) + (pc + c + t) + 2 + (c + c + 2 + (L + (t + t)))) + (pc + pc + 8 + L) := by lib_nat

theorem len_boundL (p pc c L Li i t : Nat) (hp : p <= pc + c + i) (hL : Li <= L + (i + i)) (hi : i <= t) :
    p + p + 2 + (c + c + 2 + Li) <= 2 * (t + t + 2 + (pc + pc + 2 + (c + c + 2 + L))) := by
  have hp' : p <= pc + c + t := Nat.le_trans hp (Nat.add_le_add_left hi _)
  have hL' : Li <= L + (t + t) := Nat.le_trans hL (Nat.add_le_add_left (Nat.add_le_add hi hi) _)
  rw [gapL]
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hp' hp') 2)
    (Nat.add_le_add_left hL' _)) (Nat.le_add_right _ _)

theorem cf_runL : CompF RL runL := by
  refine cf_iterG RL SL stepSL sE fE (fun w => (fE w).length) cf_stepSL
    (cf_mono IsE RL sE cf_drop rl_isE) (cf_mono IsE RL fE cf_fst rl_isE) ?_ (.mul (.c 2) .x) ?_
  · intro w hw
    have ⟨t, pc, c, rs, _, he⟩ := hw
    rw [he, fE_enc, tr_len]
  · intro w hw i hi
    have ⟨t, pc, c, rs, hl, he⟩ := hw
    rw [he, fE_enc, tr_len] at hi
    rw [he, sE_enc]
    have ⟨pc', rs', h1, h2, h3, h4⟩ := iter_shape c i (pc + c.length) pc rs (Nat.le_add_right _ _)
      (Nat.le_add_left _ _) hl
    rw [h1]
    refine And.intro (Exists.intro pc' (Exists.intro c (Exists.intro rs' (And.intro (by rw [h3]; exact hl) rfl)))) ?_
    show (zS pc' c rs').length <= 2 * (enc (tr t) (zS pc c rs)).length
    rw [zS_len, enc_len, tr_len, zS_len]
    exact len_boundL _ _ _ _ _ i t h2 h4 (Nat.le_of_lt hi)

end Found.Pnp257

#print axioms Found.Pnp257.stepSL_z
#print axioms Found.Pnp257.iter_shape
#print axioms Found.Pnp257.reg_lt
#print axioms Found.Pnp257.len_step
#print axioms Found.Pnp257.stepSL_SE
#print axioms Found.Pnp257.runL_SE
#print axioms Found.Pnp257.runL_val
#print axioms Found.Pnp257.sl_step_isE
#print axioms Found.Pnp257.cf_stepSL
#print axioms Found.Pnp257.zS_len
#print axioms Found.Pnp257.gapL
#print axioms Found.Pnp257.len_boundL
#print axioms Found.Pnp257.cf_runL
#print axioms Found.Pnp257.rl_isE
