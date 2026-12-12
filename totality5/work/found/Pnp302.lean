/-
  T330 piece 302. found/Pnp302 -- the bound-clause generator of every width (route W, step W4c (2)).

  The bound clauses of the tableau of depth T = 2^L1 and width W = 2^(L1+1) - 1 are the unit
  clauses [(false, (t, (W, b)))] for t <= T and b < k. An index is a word z of length
  L1 + (1 + k1): L1 bits u, one bit e, then k1 bits whose leading ones give b. The time word is
  u ++ [false] (value val u < 2^L1) when e is false and zs L1 ++ [true] (value 2^L1) when e is true.
  gbnd k1 sends enc (tr L1) z to the code of the clause; it is computed by one program for every
  L1 (cf_gbnd), every output is a bound clause (gbnd_in) and every bound clause is an output
  (gbnd_cover).
    * bt, gbnd, top_val, pow2_pos, pow2_up, zs_len', len_snoc, tk1, bt_prop, gbnd_val, cf_gbnd, gbnd_in, gbnd_cover.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp301

namespace Found.Pnp302

open Found.Pnp4 (enc)
open Found.Pnp9 (pow2 V bounds forR)
open Found.Pnp23 (tr)
open Found.Owf20 (zs)
open Found.Owf37 (tk dp)
open Found.Owf147 (tr_len)
open Found.Owf219 (CompF fE sE fE_enc sE_enc cf_comp cf_ext cf_mono IsE)
open Found.Owf274 (cf_one cf_cons2 cf_app2)
open Found.Owf275 (cf_tk2 cf_dp2)
open Found.Owf283 (cf_selS)
open Found.Owf295 (val)
open Found.Owf308 (lead cf_lead binB)
open Found.Pnp237 (Mem mem_forR forR_mem)
open Found.Pnp241 (selE sel_le sel_gt)
open Found.Pnp253 (trk)
open Found.Pnp270 (encCl)
open Found.Pnp271 (cf_const)
open Found.Pnp272 (cmpl cf_cmpl)
open Found.Pnp297 (val_lt bin_of ones ones_len ones_val)
open Found.Pnp298 (val_snoc lead_le tk_ex dp_ex bfield lead_field bfield_len)
open Found.Pnp299 (zs_cmpl)
open Found.Pnp300 (WP oneL fE_tr ones_tr)

/-- The time word of a bound index. -/
def bt (L1 : Nat) (z : List Bool) : List Bool :=
  selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 (lead (tk 1 (dp L1 z)))

/-- The bound-clause generator. -/
def gbnd (w : List Bool) : List Bool :=
  enc (enc [false] (enc (selE (cmpl (fE w) ++ [true]) (tk (fE w).length (sE w) ++ [false]) 1
    (lead (tk 1 (dp (fE w).length (sE w))))) (enc (oneL w) (tr (lead (dp ((fE w).length + 1) (sE w))))))) [] ++ []

theorem top_val : forall n : Nat, val (zs n ++ [true]) = pow2 n
  | 0 => rfl
  | n + 1 => by
    show val (zs n ++ [true]) + val (zs n ++ [true]) = pow2 n + pow2 n
    rw [top_val n]

theorem pow2_pos : forall n : Nat, 1 <= pow2 n
  | 0 => Nat.le_refl 1
  | n + 1 => Nat.le_trans (pow2_pos n) (Nat.le_add_right _ _)

theorem pow2_up (n : Nat) : pow2 n + 1 <= pow2 (n + 1) := Nat.add_le_add_left (pow2_pos n) (pow2 n)

theorem zs_len' : forall n : Nat, (zs n).length = n
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (zs_len' n)

theorem len_snoc (u : List Bool) (b : Bool) : (u ++ [b]).length = u.length + 1 :=
  Found.Owf37.len_app u [b]

theorem tk1 (e : Bool) : forall r : List Bool, tk 1 (e :: r) = [e]
  | [] => rfl
  | _ :: _ => rfl

/-- The time word has L1 + 1 bits and value at most 2^L1. -/
theorem bt_prop (k1 L1 : Nat) (z : List Bool) (hz : z.length = L1 + (1 + k1)) :
    (bt L1 z).length = L1 + 1 /\ val (bt L1 z) <= pow2 L1 := by
  have h1 : (tk L1 z).length = L1 := Found.Owf37.len_tk L1 _ z hz
  have d1 : (dp L1 z).length = 1 + k1 := Found.Owf37.len_dp L1 _ z hz
  cases hd : dp L1 z with
  | nil => rw [hd] at d1; exact Nat.noConfusion (d1.trans (Nat.add_comm 1 k1))
  | cons e r =>
    show (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 (lead (tk 1 (dp L1 z)))).length = L1 + 1 /\
      val (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 (lead (tk 1 (dp L1 z)))) <= pow2 L1
    rw [hd, tk1 e r]
    cases e with
    | true =>
      show (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 1).length = L1 + 1 /\
        val (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 1) <= pow2 L1
      rw [sel_le _ _ 1 1 (Nat.le_refl 1), len_snoc, zs_len', top_val]
      exact And.intro rfl (Nat.le_refl _)
    | false =>
      show (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 0).length = L1 + 1 /\
        val (selE (zs L1 ++ [true]) (tk L1 z ++ [false]) 1 0) <= pow2 L1
      rw [sel_gt _ _ 1 0 (Nat.lt_succ_self 0), len_snoc, h1, val_snoc]
      have v := val_lt (tk L1 z)
      rw [h1] at v
      exact And.intro rfl (Nat.le_trans (Nat.le_succ _) v)

theorem gbnd_val (k1 L1 : Nat) (z : List Bool) (hz : z.length = L1 + (1 + k1)) :
    gbnd (enc (tr L1) z) = encCl (L1 + 1) [(false, (val (bt L1 z), (val (ones (L1 + 1)), lead (dp (L1 + 1) z))))] := by
  have ⟨bl, _⟩ := bt_prop k1 L1 z hz
  have e1 : binB (L1 + 1) (val (bt L1 z)) = bt L1 z := by
    have b := bin_of (bt L1 z); rw [bl] at b; exact b
  have e3 : binB (L1 + 1) (val (ones (L1 + 1))) = ones (L1 + 1) := by
    have b := bin_of (ones (L1 + 1)); rw [ones_len] at b; exact b
  have h1 : fE (enc (tr L1) z) = tr L1 := fE_enc _ _
  have h2 : sE (enc (tr L1) z) = z := sE_enc _ _
  have hl : (fE (enc (tr L1) z)).length = L1 := by rw [h1]; exact tr_len L1
  unfold gbnd oneL
  rw [hl, h1, h2, zs_cmpl]
  show _ = enc (enc [false] (enc (binB (L1 + 1) (val (bt L1 z))) (enc (binB (L1 + 1) (val (ones (L1 + 1))))
    (tr (lead (dp (L1 + 1) z)))))) [] ++ []
  rw [e1, e3, ones_tr]
  rfl

theorem cf_gbnd : CompF WP gbnd := by
  have hE : forall w, WP w -> IsE w := fun w h => match h with
    | Exists.intro L1 (Exists.intro z e) => Exists.intro (tr L1) (Exists.intro z e)
  have cL : CompF WP fE := cf_mono IsE WP fE Found.Owf219.cf_fst hE
  have cZ : CompF WP sE := cf_mono IsE WP sE Found.Owf219.cf_drop hE
  have cO : CompF WP oneL := cf_app2 WP _ _ (cf_const WP [true]) cL
  have hO : forall w, WP w -> oneL w = tr ((fE w).length + 1) := fun w h =>
    congrArg (List.cons true) (fE_tr w h)
  have cT : CompF WP (fun w => tk (fE w).length (sE w)) := cf_tk2 WP fE sE cL cZ (fun w => (fE w).length) fE_tr
  have cD : CompF WP (fun w => dp (fE w).length (sE w)) := cf_dp2 WP fE sE cL cZ (fun w => (fE w).length) fE_tr
  have cE : CompF WP (fun w => tk 1 (dp (fE w).length (sE w))) :=
    cf_tk2 WP _ _ (cf_one WP) cD (fun _ => 1) (fun _ _ => rfl)
  have cEl : CompF WP (fun w => tr (lead (tk 1 (dp (fE w).length (sE w))))) :=
    cf_comp WP (fun _ => True) _ (fun y => tr (lead y)) cE (cf_lead _) (fun _ _ => True.intro)
  have cTop : CompF WP (fun w => cmpl (fE w) ++ [true]) := cf_app2 WP _ _ (cf_cmpl WP fE cL) (cf_const WP [true])
  have cLow : CompF WP (fun w => tk (fE w).length (sE w) ++ [false]) := cf_app2 WP _ _ cT (cf_const WP [false])
  have cS := cf_selS WP (fun w => cmpl (fE w) ++ [true]) (fun w => tk (fE w).length (sE w) ++ [false]) (fun _ => 1)
    (fun w => lead (tk 1 (dp (fE w).length (sE w)))) cTop cLow (cf_one WP) cEl
  have cR : CompF WP (fun w => dp ((fE w).length + 1) (sE w)) := cf_dp2 WP oneL sE cO cZ (fun w => (fE w).length + 1) hO
  have cB : CompF WP (fun w => tr (lead (dp ((fE w).length + 1) (sE w)))) :=
    cf_comp WP (fun _ => True) _ (fun y => tr (lead y)) cR (cf_lead _) (fun _ _ => True.intro)
  exact cf_app2 WP _ _ (cf_cons2 WP _ _ (cf_cons2 WP _ _ (cf_const WP [false]) (cf_cons2 WP _ _ cS (cf_cons2 WP _ _ cO cB)))
    (cf_const WP [])) (cf_const WP [])

/-- Every output on a word of the bound length is a bound clause. -/
theorem gbnd_in (k1 L1 : Nat) (z : List Bool) (hz : z.length = L1 + (1 + k1)) :
    Exists fun c => Mem c (bounds (k1 + 1) (val (ones (L1 + 1))) (pow2 L1)) /\
      gbnd (enc (tr L1) z) = encCl (L1 + 1) c := by
  have ⟨_, hv⟩ := bt_prop k1 L1 z hz
  have d2 : (dp (L1 + 1) z).length = k1 := by
    have e : z.length = (L1 + 1) + k1 := by
      rw [hz, Nat.add_assoc]
    exact Found.Owf37.len_dp (L1 + 1) k1 z e
  have hb : lead (dp (L1 + 1) z) < k1 + 1 := Nat.lt_succ_of_le (d2 ▸ lead_le _)
  refine Exists.intro _ (And.intro ?_ (gbnd_val k1 L1 z hz))
  exact forR_mem _ _ (pow2 L1 + 1) _ (Nat.lt_succ_of_le hv) (forR_mem _ _ (k1 + 1) _ hb (Or.inl rfl))

/-- Every bound clause is an output on some word of the bound length. -/
theorem gbnd_cover (k1 L1 : Nat) (c : List (Bool × V))
    (h : Mem c (bounds (k1 + 1) (val (ones (L1 + 1))) (pow2 L1))) :
    Exists fun z : List Bool => z.length = L1 + (1 + k1) /\ gbnd (enc (tr L1) z) = encCl (L1 + 1) c := by
  have ⟨t, ht, h1⟩ := mem_forR c _ (pow2 L1 + 1) h
  have ⟨b, hb, h2⟩ := mem_forR c _ (k1 + 1) h1
  have hc : c = [(false, (t, (val (ones (L1 + 1)), b)))] := match h2 with
    | Or.inl e => e
    | Or.inr f => False.elim f
  have hbk : b <= k1 := Nat.le_of_lt_succ hb
  have lb := bfield_len k1 b
  -- the time word and its index bits
  have key : Exists fun u : List Bool => Exists fun e : Bool => u.length = L1 /\
      bt L1 (u ++ (e :: bfield k1 b)) = binB (L1 + 1) t := by
    match Nat.lt_or_ge t (pow2 L1) with
    | Or.inl hlt =>
      refine Exists.intro (binB L1 t) (Exists.intro false (And.intro (Found.Owf308.binB_len L1 t) ?_))
      have lu := Found.Owf308.binB_len L1 t
      show selE (zs L1 ++ [true]) (tk L1 (binB L1 t ++ (false :: bfield k1 b)) ++ [false]) 1
        (lead (tk 1 (dp L1 (binB L1 t ++ (false :: bfield k1 b))))) = _
      rw [tk_ex _ _ L1 lu, dp_ex _ _ L1 lu, tk1 false (bfield k1 b)]
      show selE (zs L1 ++ [true]) (binB L1 t ++ [false]) 1 0 = _
      rw [sel_gt _ _ 1 0 (Nat.lt_succ_self 0)]
      apply Found.Pnp297.val_inj
      · rw [len_snoc, lu, Found.Owf308.binB_len]
      · rw [val_snoc, Found.Owf308.binB_val L1 t hlt,
          Found.Owf308.binB_val (L1 + 1) t (Nat.le_trans hlt (Nat.le_add_left _ _))]
    | Or.inr hge =>
      have et : t = pow2 L1 := Nat.le_antisymm (Nat.le_of_lt_succ ht) hge
      refine Exists.intro (zs L1) (Exists.intro true (And.intro (zs_len' L1) ?_))
      have lu := zs_len' L1
      show selE (zs L1 ++ [true]) (tk L1 (zs L1 ++ (true :: bfield k1 b)) ++ [false]) 1
        (lead (tk 1 (dp L1 (zs L1 ++ (true :: bfield k1 b))))) = _
      rw [dp_ex _ _ L1 lu, tk1 true (bfield k1 b)]
      show selE (zs L1 ++ [true]) _ 1 1 = _
      rw [sel_le _ _ 1 1 (Nat.le_refl 1)]
      apply Found.Pnp297.val_inj
      · rw [len_snoc, lu, Found.Owf308.binB_len]
      · rw [top_val, Found.Owf308.binB_val (L1 + 1) t (by rw [et]; exact pow2_up L1), et]
  have ⟨u, e, lu, hk⟩ := key
  have hz : (u ++ (e :: bfield k1 b)).length = L1 + (1 + k1) := by
    rw [Found.Owf37.len_app, lu]
    show L1 + ((bfield k1 b).length + 1) = _
    rw [lb, Nat.add_comm k1 1]
  refine Exists.intro _ (And.intro hz ?_)
  rw [gbnd_val k1 L1 _ hz, hc]
  have hbt : val (bt L1 (u ++ (e :: bfield k1 b))) = t := by
    rw [hk]
    exact Found.Owf308.binB_val (L1 + 1) t (Nat.le_trans ht (pow2_up L1))
  have hdp : dp (L1 + 1) (u ++ (e :: bfield k1 b)) = bfield k1 b := by
    have e2 : u ++ (e :: bfield k1 b) = (u ++ [e]) ++ bfield k1 b := (Found.Owf140.app_assoc' u [e] (bfield k1 b)).symm
    rw [e2]
    exact dp_ex _ _ (L1 + 1) ((len_snoc u e).trans (congrArg (fun n => n + 1) lu))
  rw [hbt, hdp, lead_field k1 b hbk]

end Found.Pnp302

#print axioms Found.Pnp302.top_val
#print axioms Found.Pnp302.pow2_pos
#print axioms Found.Pnp302.pow2_up
#print axioms Found.Pnp302.zs_len'
#print axioms Found.Pnp302.len_snoc
#print axioms Found.Pnp302.tk1
#print axioms Found.Pnp302.bt_prop
#print axioms Found.Pnp302.gbnd_val
#print axioms Found.Pnp302.cf_gbnd
#print axioms Found.Pnp302.gbnd_in
#print axioms Found.Pnp302.gbnd_cover
