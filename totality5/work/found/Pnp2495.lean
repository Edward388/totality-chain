/-
  T330 piece 2495. found/Pnp2495 -- W37 tool (cc), step 4: Sigma_3-SAT is not decided by small MOD_2 o MOD_3 formulas.
  Walls avoided: W48 (target OR through Pnp2494, not IP), W43 at depth 2 (top MOD_2 of unbounded fan-in over MOD_3
  gates of unbounded fan-in), W49.
  Substituting the template bits (constants or input variables) into a MOD_3 gate keeps it a MOD_3 gate: the gate
  (a, b) over the template t becomes (pa a t).1 with constant (pa a t).2 + b (lin_fill, through upd_lin). Negating the
  inputs keeps it too: a -> 2a, b -> b + sum a (lin_neg). So a MOD_2 o MOD_3 formula G deciding Sig3Lang on the input
  length of the OR template gives, after projection, one extra constant gate and input negation, a MOD_2 o MOD_3
  formula for AND_m, and Pnp2493.mod23_and gives 3^m <= 2^m * 2 (|G| + 1) (sig3_mod23).
    * zs, updS, pa, sumS, prjG, negG, cg;
    * addS_assoc, addS_comm4, lin_split, len_zs, len_upd, upd_lin, lin_zs, len_pa, lin_fill, lin_neg, len_negA,
      xor_prj, all_prj, xor_neg, all_neg, len_mapN, or_list, sig3_mod23.
  CIC dependence: none.
-/
import found.Pnp2493
import found.Pnp2494
import lib.Semi
namespace Found.Pnp2495
set_option autoImplicit false
open Found.Pnp2492 (S3 eqS)
open Found.Pnp2493 (addS dS lin nzB Gate xorG andB AllG mod23_and)
open LibAccBinCnf (fillB fill)
open LibAccMcsp (mapB)
open LibAccSig3Bin (Sig3Lang encSig3 shiftF)
open LibAccEwAF2 (asgB)

def zs : Nat -> List S3
  | 0 => []
  | m + 1 => .s0 :: zs m

/-- Add j at position p. -/
def updS : List S3 -> Nat -> S3 -> List S3
  | [], _, _ => []
  | h :: a, 0, j => addS h j :: a
  | h :: a, p + 1, j => h :: updS a p j

/-- The projected coefficients over m variables and the constant collected from constant template bits. -/
def pa (m : Nat) : List S3 -> List (Sum Bool Nat) -> Prod (List S3) S3
  | [], _ => (zs m, .s0)
  | _ :: _, [] => (zs m, .s0)
  | j :: a, Sum.inl c :: t => ((pa m a t).1, addS (cond c j .s0) (pa m a t).2)
  | j :: a, Sum.inr p :: t => (updS (pa m a t).1 p j, (pa m a t).2)

def sumS : List S3 -> S3
  | [] => .s0
  | j :: a => addS j (sumS a)

def prjG (m : Nat) (t : List (Sum Bool Nat)) : List Gate -> List Gate
  | [] => []
  | g :: G => ((pa m g.1 t).1, addS (pa m g.1 t).2 g.2) :: prjG m t G

def negG : List Gate -> List Gate
  | [] => []
  | g :: G => (g.1.map dS, addS g.2 (sumS g.1)) :: negG G

/-- The constant gate true. -/
def cg (m : Nat) : Gate := (zs m, .s1)

theorem addS_assoc (a b c : S3) : addS (addS a b) c = addS a (addS b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem addS_comm4 (a b c : S3) : addS a (addS b c) = addS b (addS a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem lin_split : forall (a : List S3) (b : S3) (y : List Bool), lin a b y = addS (lin a .s0 y) b
  | [], b, [] => by cases b <;> rfl
  | [], b, _ :: _ => by cases b <;> rfl
  | _ :: _, b, [] => by cases b <;> rfl
  | j :: a, b, c :: y => by
    show addS (cond c j .s0) (lin a b y) = addS (addS (cond c j .s0) (lin a .s0 y)) b
    rw [lin_split a b y, addS_assoc]

theorem len_zs : forall m : Nat, (zs m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (len_zs m)

theorem len_upd : forall (a : List S3) (p : Nat) (j : S3), (updS a p j).length = a.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: a, p + 1, j => congrArg Nat.succ (len_upd a p j)

theorem upd_lin : forall (a : List S3) (x : List Bool) (p : Nat) (j : S3), a.length = x.length ->
    lin (updS a p j) .s0 x = addS (cond (asgB x p) j .s0) (lin a .s0 x)
  | [], [], p, j, _ => by cases p <;> cases j <;> rfl
  | [], _ :: _, _, _, h => Nat.noConfusion h
  | _ :: _, [], _, _, h => Nat.noConfusion h
  | h :: a, c :: x, 0, j, _ => by
    show addS (cond c (addS h j) .s0) (lin a .s0 x) = addS (cond c j .s0) (addS (cond c h .s0) (lin a .s0 x))
    cases c <;> cases h <;> cases j <;> cases lin a .s0 x <;> rfl
  | h :: a, c :: x, p + 1, j, hl => by
    show addS (cond c h .s0) (lin (updS a p j) .s0 x) = addS (cond (asgB x p) j .s0) (addS (cond c h .s0) (lin a .s0 x))
    rw [upd_lin a x p j (Nat.succ.inj hl), addS_comm4]

theorem lin_zs : forall x : List Bool, lin (zs x.length) .s0 x = .s0
  | [] => rfl
  | c :: x => by
    show addS (cond c .s0 .s0) (lin (zs x.length) .s0 x) = .s0
    rw [lin_zs x]; cases c <;> rfl

theorem len_pa (m : Nat) : forall (a : List S3) (t : List (Sum Bool Nat)), (pa m a t).1.length = m
  | [], _ => len_zs m
  | _ :: _, [] => len_zs m
  | _ :: a, Sum.inl _ :: t => len_pa m a t
  | j :: a, Sum.inr p :: t => (len_upd _ p j).trans (len_pa m a t)

/-- **Projection of a MOD_3 linear form through the template.** -/
theorem lin_fill (x : List Bool) : forall (a : List S3) (t : List (Sum Bool Nat)), a.length = t.length ->
    lin a .s0 (fill (asgB x) t) = addS (lin (pa x.length a t).1 .s0 x) (pa x.length a t).2
  | [], [], _ => by
    show Found.Pnp2493.lin [] .s0 [] = addS (lin (zs x.length) .s0 x) .s0
    rw [lin_zs]; rfl
  | [], _ :: _, h => Nat.noConfusion h
  | _ :: _, [], h => Nat.noConfusion h
  | j :: a, Sum.inl c :: t, h => by
    show addS (cond c j .s0) (lin a .s0 (fill (asgB x) t)) =
      addS (lin (pa x.length a t).1 .s0 x) (addS (cond c j .s0) (pa x.length a t).2)
    rw [lin_fill x a t (Nat.succ.inj h), addS_comm4]
  | j :: a, Sum.inr p :: t, h => by
    show addS (cond (asgB x p) j .s0) (lin a .s0 (fill (asgB x) t)) =
      addS (lin (updS (pa x.length a t).1 p j) .s0 x) (pa x.length a t).2
    rw [lin_fill x a t (Nat.succ.inj h), upd_lin _ x p j (len_pa x.length a t), addS_assoc]

theorem lin_neg : forall (a : List S3) (b : S3) (x : List Bool), a.length = x.length ->
    lin (a.map dS) (addS b (sumS a)) x = lin a b (x.map (fun c => !c))
  | [], b, [], _ => by cases b <;> rfl
  | [], _, _ :: _, h => Nat.noConfusion h
  | _ :: _, _, [], h => Nat.noConfusion h
  | j :: a, b, c :: x, hl => by
    show addS (cond c (dS j) .s0) (lin (a.map dS) (addS b (addS j (sumS a))) x) =
      addS (cond (!c) j .s0) (lin a b (x.map (fun c => !c)))
    rw [← lin_neg a b x (Nat.succ.inj hl), lin_split (a.map dS) (addS b (addS j (sumS a))) x,
      lin_split (a.map dS) (addS b (sumS a)) x]
    generalize lin (a.map dS) .s0 x = q; generalize sumS a = r
    cases c <;> cases j <;> cases b <;> cases q <;> cases r <;> rfl

theorem len_negA : forall a : List S3, (a.map dS).length = a.length := Found.Pnp2493.len_map

theorem xor_prj (x : List Bool) (t : List (Sum Bool Nat)) : forall G : List Gate, AllG t.length G ->
    xorG (prjG x.length t G) x = xorG G (fill (asgB x) t)
  | [], _ => rfl
  | g :: G, h => by
    show xor (nzB (lin (pa x.length g.1 t).1 (addS (pa x.length g.1 t).2 g.2) x)) (xorG (prjG x.length t G) x) =
      xor (nzB (lin g.1 g.2 (fill (asgB x) t))) (xorG G (fill (asgB x) t))
    rw [xor_prj x t G h.2, lin_split g.1 g.2, lin_fill x g.1 t h.1, lin_split, addS_assoc]

theorem all_prj (m : Nat) (t : List (Sum Bool Nat)) : forall G : List Gate, AllG m (prjG m t G)
  | [] => True.intro
  | g :: G => ⟨len_pa m g.1 t, all_prj m t G⟩

theorem xor_neg (x : List Bool) : forall G : List Gate, AllG x.length G ->
    xorG (negG G) x = xorG G (x.map (fun c => !c))
  | [] => fun _ => rfl
  | g :: G => fun h => by
    show xor (nzB (lin (g.1.map dS) (addS g.2 (sumS g.1)) x)) (xorG (negG G) x) =
      xor (nzB (lin g.1 g.2 (x.map (fun c => !c)))) (xorG G (x.map (fun c => !c)))
    rw [lin_neg g.1 g.2 x h.1, xor_neg x G h.2]

theorem all_neg (m : Nat) : forall G : List Gate, AllG m G -> AllG m (negG G)
  | [], _ => True.intro
  | g :: G, h => ⟨(len_negA g.1).trans h.1, all_neg m G h.2⟩

theorem len_mapN : forall x : List Bool, (x.map (fun c => !c)).length = x.length
  | [] => rfl
  | _ :: x => congrArg Nat.succ (len_mapN x)

theorem or_list : forall x : List Bool, Found.Pnp2494.orN (asgB (x.map (fun c => !c))) 0 x.length = !(andB x)
  | [] => rfl
  | c :: x => by
    show ((!c) || Found.Pnp2494.orN (asgB ((!c) :: x.map (fun c => !c))) (0 + 1) x.length) = !(c && andB x)
    rw [or_shift, or_list x]
    cases c <;> rfl
  where or_shift (b : Bool) (u : List Bool) : forall (k p : Nat),
      Found.Pnp2494.orN (asgB (b :: u)) (p + 1) k = Found.Pnp2494.orN (asgB u) p k
    | 0, _ => rfl
    | k + 1, p => by
      show (asgB u p || Found.Pnp2494.orN (asgB (b :: u)) (p + 1 + 1) k) = (asgB u p || Found.Pnp2494.orN (asgB u) (p + 1) k)
      rw [or_shift b u k (p + 1)]

/-- **A MOD_2 o MOD_3 formula deciding Sig3Lang on the OR template length has 3^m <= 2^m * 2 (|G| + 1).** -/
theorem sig3_mod23 (L : List Bool -> Bool) (hL : forall y, (L y = true -> Sig3Lang y) /\ (Sig3Lang y -> L y = true))
    (m W : Nat) (hW : 4 <= 2 ^ W) (G : List Gate) (hG : AllG (Found.Pnp2494.tO m W).length G)
    (hd : forall y : List Bool, y.length = (Found.Pnp2494.tO m W).length -> xorG G y = L y) :
    3 ^ m <= 2 ^ m * (2 * (G.length + 1)) := by
  have hlen : forall G : List Gate, (negG (prjG m (Found.Pnp2494.tO m W) G)).length = G.length := by
    intro G; induction G with
    | nil => rfl
    | cons g G ih => exact congrArg Nat.succ ih
  have hc : (cg m :: negG (prjG m (Found.Pnp2494.tO m W) G)).length = G.length + 1 := congrArg Nat.succ (hlen G)
  rw [← hc]
  apply mod23_and m (cg m :: negG (prjG m (Found.Pnp2494.tO m W) G))
    (show (zs m).length = m /\ AllG m (negG (prjG m (Found.Pnp2494.tO m W) G)) from ⟨len_zs m, all_neg m _ (all_prj m _ G)⟩)
  intro x hx
  have hx' : (x.map (fun c => !c)).length = m := (len_mapN x).trans hx
  show xor (nzB (lin (zs m) .s1 x)) (xorG (negG (prjG m (Found.Pnp2494.tO m W) G)) x) = andB x
  have c1 : nzB (lin (zs m) .s1 x) = true := by
    rw [lin_split, ← hx, lin_zs]; rfl
  have e := xor_prj (x.map (fun c => !c)) (Found.Pnp2494.tO m W) G hG
  rw [hx'] at e
  rw [c1, xor_neg x _ (by rw [hx]; exact all_prj m _ G), e,
    hd (fill (asgB (x.map (fun c => !c))) (Found.Pnp2494.tO m W)) (LibAccNechCount.len_map _ _), Found.Pnp2494.fill_tO]
  have sp := Found.Pnp2494.sig3_or (asgB (x.map (fun c => !c))) m W hW
  have ho : Found.Pnp2494.orN (asgB (x.map (fun c => !c))) 0 m = !(andB x) := by rw [← hx]; exact or_list x
  rw [ho] at sp
  cases ha : andB x with
  | true =>
    cases hl : L (encSig3 W (shiftF (Found.Pnp2464.fC (asgB (x.map (fun c => !c))) (Found.Pnp2494.oT m)))) with
    | false => rfl
    | true =>
      have q := sp.1 ((hL _).1 hl)
      rw [ha] at q
      exact Bool.noConfusion q
  | false =>
    rw [ha] at sp
    rw [(hL _).2 (sp.2 rfl)]; rfl

end Found.Pnp2495

#print axioms Found.Pnp2495.addS_assoc
#print axioms Found.Pnp2495.addS_comm4
#print axioms Found.Pnp2495.lin_split
#print axioms Found.Pnp2495.len_zs
#print axioms Found.Pnp2495.len_upd
#print axioms Found.Pnp2495.upd_lin
#print axioms Found.Pnp2495.lin_zs
#print axioms Found.Pnp2495.len_pa
#print axioms Found.Pnp2495.lin_fill
#print axioms Found.Pnp2495.lin_neg
#print axioms Found.Pnp2495.len_negA
#print axioms Found.Pnp2495.xor_prj
#print axioms Found.Pnp2495.all_prj
#print axioms Found.Pnp2495.xor_neg
#print axioms Found.Pnp2495.all_neg
#print axioms Found.Pnp2495.len_mapN
#print axioms Found.Pnp2495.or_list
#print axioms Found.Pnp2495.sig3_mod23
