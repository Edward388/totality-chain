/-
  T330 piece 3147. found/Pnp3147 -- H67 route (i), MagU piece MU3c-28b-6e: the round query context by one program.
  The round input is enc (tr m) (stQ y T c' ps) with the parameters after the table, c' = enc (tr n) (enc (tr L)
  (enc (tr l) c'')). cntF counts the entries of an encoded list (mapR of the constant [true]: tr of the length,
  cntF_val). ctxF reads m, n, L, l, the table and the round points, and assembles the six parts of window 4's ctxQ:
  tr (l L), tr l, the pair part enc (tr (n+1)) (enc (tr L) (enc (tr |pairs|) (feedF ...))) (Pnp3139), false :: zs (l L),
  tr m and tr (m (l L + 1)); it is one program (cf_ctxF) and its value is ctxQ n L l m (bit of T) (ps, y) (ctxF_val).
    * cntF, cat_one, cntF_val, cf_cntF, len_pairs, QIn, pS, pC, pN, pL, pl, cf_ctxF, ctxF, ctxF_val.
  CIC dependence: none.
-/
import found.Pnp3139
import found.Pnp3122
import found.Owf280
import found.Pnp2946
namespace Found.Pnp3147
set_option autoImplicit false
open Found.Pnp3 (PE pe)
open Found.Pnp4 (enc)
open Found.Pnp23 (tr)
open Found.Pnp614 (cList)
open Found.Owf219 (CompF cf_comp cf_mono cf_ext)
open Found.Owf274 (cf_cons2 cf_app2 cf_mul2)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp2181 (sET sET_enc cf_sET)
open Found.Pnp1001 (mapR catM RM cf_mapR mapR_val)
open Found.Pnp3108 (revL)
open Found.Pnp3127 (cf_c InT)
open Found.Pnp3129 (LenT)
open Found.Pnp3137 (ptsF ptsF_val cf_ptsF)
open Found.Pnp3139 (stQ InQ feedF cf_feedF feedF_val)
open Found.Pnp3122 (ctx ctxQ)

/-- the number of entries of an encoded list, in unary. -/
def cntF (w : List Bool) : List Bool := mapR (fun _ => [true]) [] w

theorem cat_one (c : List Bool) : forall xs : List (List Bool),
    catM (fun x => (fun _ => [true]) (enc c (enc x []))) xs = tr xs.length
  | [] => rfl
  | _ :: xs => congrArg (List.cons true) (cat_one c xs)

theorem cntF_val (c : List Bool) (xs : List (List Bool)) : cntF (enc c (enc (cList (fun x => x) xs) [])) = tr xs.length :=
  (mapR_val _ [] c xs).trans (cat_one c xs)

theorem cf_cntF : CompF (RM (fun _ => True) (fun _ => True) (fun _ => [true]) (.c 1)) cntF :=
  cf_mapR (fun _ => [true]) [] (fun _ => True) (fun _ => True) (.c 1) (Found.Pnp271.cf_const _ [true])
    (Found.Owf222.cf_nil _) (fun _ _ => True.intro)

theorem len_pairs (f : List Bool -> Bool) : forall ys : List (List Bool), (Found.Pnp2673.pairsOf f ys).length = ys.length
  | [] => rfl
  | _ :: ys => congrArg Nat.succ (len_pairs f ys)

/-- the round inputs. -/
def QIn (z : List Bool) : Prop :=
  Exists fun m : Nat => Exists fun n : Nat => Exists fun L : Nat => Exists fun l : Nat =>
  Exists fun c'' : List Bool => Exists fun y : List Bool => Exists fun T : List Bool => Exists fun ps : List (List Bool) =>
    z = enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) /\ LenT T.length (ps ++ [y])

def pS (z : List Bool) : List Bool := sET z
def pC (z : List Bool) : List Bool := sET (fET (sET (sET z)))
def pN (z : List Bool) : List Bool := fET (pC z)
def pL (z : List Bool) : List Bool := fET (sET (pC z))
def pl (z : List Bool) : List Bool := fET (sET (sET (pC z)))

section
variable (m n L l : Nat) (c'' y T : List Bool) (ps : List (List Bool))

theorem pS_v : pS (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
    stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps := sET_enc _ _
theorem pC_v : pC (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
    enc (tr n) (enc (tr L) (enc (tr l) c'')) := by
  unfold pC stQ
  rw [sET_enc, sET_enc, fET_enc, sET_enc]
theorem pN_v : pN (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = tr n := by
  unfold pN
  rw [pC_v, fET_enc]
theorem pL_v : pL (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = tr L := by
  unfold pL
  rw [pC_v, sET_enc, fET_enc]
theorem pl_v : pl (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = tr l := by
  unfold pl
  rw [pC_v, sET_enc, sET_enc, fET_enc]
theorem pm_v : fET (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) = tr m := fET_enc _ _

end

/-- the round query context. -/
def ctxF (z : List Bool) : List Bool :=
  ctx (tr ((pl z).length * (pL z).length)) (pl z)
    (enc (true :: pN z) (enc (pL z) (enc (cntF (enc [] (enc (ptsF (pS z)) []))) (feedF (pS z)))))
    ([false] ++ Found.Owf20.zs ((pl z).length * (pL z).length)) (fET z)
    (tr ((fET z).length * ((pl z).length * (pL z).length + 1)))

theorem len_tr : forall k : Nat, (tr k).length = k
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (len_tr k)

theorem zs_eq : forall k : Nat, Found.Owf20.zs k = Found.Pnp2654.zs k
  | 0 => rfl
  | k + 1 => congrArg (List.cons false) (zs_eq k)

/-- **the value: window 4's round query context.** -/
theorem ctxF_val (m n L l : Nat) (c'' y T : List Bool) (ps : List (List Bool)) (hL : LenT T.length (ps ++ [y]))
    (hI : InT T (ps ++ [y])) :
    ctxF (enc (tr m) (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps)) =
      ctxQ n L l m (fun q => Found.Pnp3127.nthD T (Found.Owf295.val q)) (ps, y) := by
  unfold ctxF
  have hp : ptsF (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) = cList (fun x => x) (ps ++ [y]) := ptsF_val y _ ps
  rw [pl_v, pL_v, pN_v, pS_v, pm_v, len_tr, len_tr, len_tr, feedF_val y T _ ps hL hI, hp, cntF_val, zs_eq]
  unfold ctxQ
  rw [len_pairs]
  rfl

theorem tot {h : List Bool -> List Bool} (c : CompF (fun _ => True) h) : CompF QIn h :=
  cf_mono _ _ h c (fun _ _ => True.intro)

/-- **ctxF is one program.** -/
theorem cf_ctxF : CompF QIn ctxF := by
  have cS : CompF (fun _ => True) pS := cf_sET
  have cC : CompF (fun _ => True) pC :=
    cf_c (fun z => sET (sET z)) (fun z => sET (fET z)) (cf_c sET sET cf_sET cf_sET) (cf_c fET sET cf_fET cf_sET)
  have cN : CompF QIn pN := tot (cf_c pC fET cC cf_fET)
  have cL : CompF QIn pL := tot (cf_c pC (fun z => fET (sET z)) cC (cf_c sET fET cf_sET cf_fET))
  have cl : CompF QIn pl := tot (cf_c pC (fun z => fET (sET (sET z))) cC
    (cf_c (fun z => sET (sET z)) fET (cf_c sET sET cf_sET cf_sET) cf_fET))
  have cm : CompF QIn fET := tot cf_fET
  have eL : forall z, QIn z -> pL z = tr (pL z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pL_v, len_tr]
  have el : forall z, QIn z -> pl z = tr (pl z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pl_v, len_tr]
  have em : forall z, QIn z -> fET z = tr (fET z).length := fun z hz => by
    match hz with
    | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ => rw [e, pm_v, len_tr]
  have c1 : CompF QIn (fun z => tr ((pl z).length * (pL z).length)) :=
    cf_mul2 QIn pL pl cL cl (fun z => (pL z).length) (fun z => (pl z).length) eL el
  have cZ : CompF QIn (fun z => Found.Owf20.zs ((pl z).length * (pL z).length)) := by
    have c := cf_comp QIn Found.Owf220.IsU _ (fun w => Found.Owf20.zs w.length) c1 Found.Owf280.cf_zsU
      (fun z _ => ⟨_, rfl⟩)
    exact cf_ext QIn _ _ c (fun z _ => by rw [len_tr])
  have c4 : CompF QIn (fun z => [false] ++ Found.Owf20.zs ((pl z).length * (pL z).length)) :=
    cf_app2 QIn _ _ (Found.Pnp271.cf_const _ [false]) cZ
  have c1s : CompF QIn (fun z => true :: tr ((pl z).length * (pL z).length)) := Found.Pnp2946.cf_cons1 _ c1
  have c6 : CompF QIn (fun z => tr ((fET z).length * ((pl z).length * (pL z).length + 1))) :=
    cf_mul2 QIn _ fET c1s cm (fun z => (pl z).length * (pL z).length + 1) (fun z => (fET z).length) (fun _ _ => rfl) em
  have cP : CompF QIn (fun z => ptsF (pS z)) :=
    cf_comp QIn (Found.Pnp3137.InP (fun _ => True)) pS ptsF (tot cS) (cf_ptsF _) (fun z hz => by
      match hz with
      | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ =>
        rw [e, pS_v]
        exact ⟨y, enc T (enc (tr n) (enc (tr L) (enc (tr l) c''))), revL ps, rfl, True.intro⟩)
  have cK : CompF QIn (fun z => cntF (enc [] (enc (ptsF (pS z)) []))) :=
    cf_comp QIn _ (fun z => enc [] (enc (ptsF (pS z)) [])) cntF
      (cf_cons2 QIn _ _ (Found.Owf222.cf_nil _) (cf_cons2 QIn _ _ cP (Found.Owf222.cf_nil _))) cf_cntF (fun z hz => by
        match hz with
        | ⟨m, n, L, l, c'', y, T, ps, e, _⟩ =>
          rw [e, pS_v]
          have hp : ptsF (stQ y T (enc (tr n) (enc (tr L) (enc (tr l) c''))) ps) = cList (fun x => x) (ps ++ [y]) :=
            ptsF_val y _ ps
          rw [hp]
          refine ⟨[], ps ++ [y], rfl, True.intro, fun _ _ => True.intro, fun _ _ => Nat.le_refl 1⟩)
  have cF : CompF QIn (fun z => feedF (pS z)) :=
    cf_comp QIn InQ pS feedF (tot cS) cf_feedF (fun z hz => by
      match hz with
      | ⟨m, n, L, l, c'', y, T, ps, e, hL⟩ =>
        rw [e, pS_v]
        exact ⟨y, T, _, ps, rfl, hL⟩)
  have c3 : CompF QIn (fun z => enc (true :: pN z) (enc (pL z) (enc (cntF (enc [] (enc (ptsF (pS z)) []))) (feedF (pS z))))) :=
    cf_cons2 QIn _ _ (Found.Pnp2946.cf_cons1 _ cN) (cf_cons2 QIn _ _ cL (cf_cons2 QIn _ _ cK cF))
  exact cf_cons2 QIn _ _ c1 (cf_cons2 QIn _ _ cl (cf_cons2 QIn _ _ c3 (cf_cons2 QIn _ _ c4 (cf_cons2 QIn _ _ cm
    (cf_cons2 QIn _ _ c6 (Found.Owf222.cf_nil _))))))

end Found.Pnp3147

#print axioms Found.Pnp3147.cat_one
#print axioms Found.Pnp3147.cntF_val
#print axioms Found.Pnp3147.cf_cntF
#print axioms Found.Pnp3147.len_pairs
#print axioms Found.Pnp3147.pS_v
#print axioms Found.Pnp3147.pC_v
#print axioms Found.Pnp3147.pN_v
#print axioms Found.Pnp3147.pL_v
#print axioms Found.Pnp3147.pl_v
#print axioms Found.Pnp3147.pm_v
#print axioms Found.Pnp3147.len_tr
#print axioms Found.Pnp3147.zs_eq
#print axioms Found.Pnp3147.ctxF_val
#print axioms Found.Pnp3147.tot
#print axioms Found.Pnp3147.cf_ctxF
