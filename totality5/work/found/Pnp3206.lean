/-
  T330 piece 3206. found/Pnp3206 -- H67 route (i), MagU piece MU3c-28b-6r12a: the widened loop has the old values. At a
  loop state whose candidate points all have length with 2^|y| = |T|, every query of the round lies in the old domain
  (d0_of of Pnp3168 with qin_of of Pnp3170), where the widened query QF0 and the old query QF agree (qL0_eq of Pnp3175;
  qf_agree). So the answer lists, the candidate lists and the round step agree (ans_agree, us_agree, fr2_agree), and two
  loops whose steps agree on an invariant that the second step keeps have the same iterates (iter_agree).
    * qf_agree, mapB_congr, ans_agree, lmap_congr, us_agree, fr2_agree, iter_agree.
  CIC dependence: none.
-/
import found.Pnp3192
import found.Pnp3168
import found.Pnp3170
namespace Found.Pnp3206
set_option autoImplicit false
open Found.Pnp4 (enc)
open Found.Pnp2965 (cV)
open Found.Pnp2968
open Found.Pnp23 (tr)
open Found.Pnp9 (pow2)
open Found.Owf215 (iterL)
open Found.Pnp614 (cList)
open Found.Pnp3028 (CT)
open Found.Pnp3037 (mapB)
open Found.Pnp3061 (ansOf)
open Found.Pnp3067 (stepR)
open Found.Pnp3102 (usOf2)
open Found.Pnp3105 (Fr2)
open Found.Pnp3108 (revL)
open Found.Pnp3112 (seedL)
open Found.Pnp3160 (ctxG selS)
open Found.Pnp3166 (QF)
open Found.Pnp3176 (QF0)

/-- **on a state query with a point of the right length the two queries agree.** -/
theorem qf_agree (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : yst.2 = revL ps)
    (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool) (hMg : M <= gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (y' x : List Bool) (hy' : pow2 y'.length = T.length) (hx : List.Mem x (seedL tr M)) :
    QF0 (enc (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y') (enc x [])) = QF (enc (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y') (enc x [])) := by
  have ⟨m, hm, e⟩ := Found.Pnp3170.mem_seedL M x hx
  rw [e]
  have hmg : m < gs.length := Nat.lt_of_lt_of_le hm hMg
  have ⟨ws, hs⟩ := hsel m hmg
  have hd := Found.Pnp3168.d0_of yst ps hy T y' m n L l hh gs rest ws hmg hs
    (Found.Pnp3170.qin_of m n L l (ctxG hh gs rest) y' T ps hps hy')
  generalize enc (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y') (enc (tr m) []) = w at hd
  have hq := hd.1
  unfold QF0 QF Found.Pnp3111.qfL
  exact Found.Pnp3175.qL0_eq _ _ _ hq

theorem mapB_congr (g1 g2 : List Bool -> Bool) : forall xs : List (List Bool), (forall x, List.Mem x xs -> g1 x = g2 x) ->
    mapB g1 xs = mapB g2 xs
  | [], _ => rfl
  | x :: xs, h => by
    show g1 x :: mapB g1 xs = g2 x :: mapB g2 xs
    rw [h x (.head _), mapB_congr g1 g2 xs (fun z hz => h z (.tail _ hz))]

/-- **the answer lists agree.** -/
theorem ans_agree (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool)) (hy : yst.2 = revL ps)
    (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool) (hMg : M <= gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (y' : List Bool) (hy' : pow2 y'.length = T.length) :
    ansOf QF0 (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) (seedL tr M) y' = ansOf QF (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) (seedL tr M) y' :=
  mapB_congr _ _ (seedL tr M) (fun x hx =>
    congrArg Found.Pnp2676.HitL (qf_agree yst ps hy T n L l hh M gs rest hMg hsel hps y' x hy' hx))

theorem lmap_congr {A B : Type} (f g : A -> B) : forall l : List A, (forall y, List.Mem y l -> f y = g y) ->
    l.map f = l.map g
  | [], _ => rfl
  | y :: l, h => by
    show f y :: l.map f = g y :: l.map g
    rw [h y (.head _), lmap_congr f g l (fun z hz => h z (.tail _ hz))]

section
variable {TT : Ty}

/-- **the candidate lists agree.** -/
theorem us_agree (pt : List Bool -> Ty.D TT) (yst : Ty.D (CT (.list (.list .bool)))) (ps : List (List Bool))
    (hy : yst.2 = revL ps) (T : List Bool) (n L l hh M : Nat) (gs : List (List Bool)) (rest : List Bool)
    (hMg : M <= gs.length)
    (hsel : forall m, m < gs.length -> Exists fun ws : List (List Bool) => selS gs m = cList (fun x => x) ws)
    (hps : forall q, List.Mem q ps -> pow2 q.length = T.length)
    (ys : List (List Bool)) (hys : forall y, List.Mem y ys -> pow2 y.length = T.length) :
    usOf2 QF0 pt (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) (seedL tr M) ys = usOf2 QF pt (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) (seedL tr M) ys :=
  lmap_congr _ _ ys (fun y hy2 =>
    congrArg (fun a => (a, pt (enc (enc (cV (vc (CT (.list (.list .bool))) yst)) (enc T (enc (tr n) (enc (tr L) (enc (tr l) (ctxG hh gs rest)))))) y))) (ans_agree yst ps hy T n L l hh M gs rest hMg hsel hps y (hys y hy2)))

/-- **the round steps agree when the candidate lists do.** -/
theorem fr2_agree (pt : List Bool -> Ty.D TT) (s : List Bool)
    (h : usOf2 QF0 pt (Found.Pnp3078.c0S s) (Found.Pnp3078.xsS s) (Found.Pnp3078.ysS s) =
      usOf2 QF pt (Found.Pnp3078.c0S s) (Found.Pnp3078.xsS s) (Found.Pnp3078.ysS s)) :
    Fr2 QF0 pt s = Fr2 QF pt s := by
  unfold Fr2
  rw [h]

end

/-- **two loops whose steps agree on a kept invariant have the same iterates.** -/
theorem iter_agree (F1 F2 : List Bool -> List Bool) (Inv : List Bool -> Prop) (hF : forall s, Inv s -> F1 s = F2 s)
    (hI : forall s, Inv s -> Inv (stepR F2 s)) : forall (j : Nat) (x : List Bool), Inv x ->
    iterL (stepR F1) j x = iterL (stepR F2) j x
  | 0, _, _ => rfl
  | j + 1, x, h => by
    have e : stepR F1 x = stepR F2 x := by
      unfold stepR
      rw [hF x h]
    show iterL (stepR F1) j (stepR F1 x) = iterL (stepR F2) j (stepR F2 x)
    rw [e]
    exact iter_agree F1 F2 Inv hF hI j _ (hI x h)

end Found.Pnp3206

#print axioms Found.Pnp3206.qf_agree
#print axioms Found.Pnp3206.mapB_congr
#print axioms Found.Pnp3206.ans_agree
#print axioms Found.Pnp3206.lmap_congr
#print axioms Found.Pnp3206.us_agree
#print axioms Found.Pnp3206.fr2_agree
#print axioms Found.Pnp3206.iter_agree
