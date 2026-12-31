/-
  T330 piece 1049. found/Pnp1049 -- the Karp--Lipton walk is computed (route (a)-3: the greedy walk
  gr (cOf C o) R [] of Pnp1044, driven by a circuit given by its description bits d = encD C o,
  is a computed map of enc d (1^R); each of the R steps asks the circuit value cvpZ (Pnp968) on
  the padded prefix zs r ++ true :: (p ++ [true]) and appends the answer).

  gr_step, gr_congr: the walk as a loop, and its dependence on the oracle values only. asg_rdW,
  accC_congr: the input reading of cOf and of cvpZ agree. cD d: the oracle read from description
  bits; cD_enc: on encD C o it is cOf C o. stG: one step on the state enc d (enc (1^(r+1)) p).
  walkF: the walk on enc d (1^R); cf_walk: walkF is computed; walk_val: walkF (enc (encD C o) (1^R))
  is gr (cOf C o) R [].
    * gr_step, gr_congr, asg_rdW, accC_congr, cmpl_tr, cD, cD_enc, SS, stG, stG_val, iter_stG,
      iter_shape, x0W, walkF, len_arith, cf_stG, cf_walk, walk_val.
  Written with ASCII forms only. CIC dependence: none.
-/
import found.Pnp1047
import found.Pnp968
import found.Pnp1013
import found.Pnp272
import found.Pnp754
import found.Owf229

namespace Found.Pnp1049

open Found.Pnp3 (PE pe)
open Found.Pnp23 (tr)
open Found.Pnp4 (enc)
open Found.Owf37 (dp)
open Found.Owf215 (iterL)
open Found.Owf219 (CompF cf_comp cf_ext)
open Found.Pnp272 (cmpl cmpl_cons cf_cmpl)
open Found.Pnp261 (fET fET_enc cf_fET)
open Found.Pnp965 (sET sET_enc cf_sET)
open Found.Pnp1013 (fET_le sET_le)
open Found.Pnp1035 (gr)
open Found.Pnp1044 (padF cOf)
open Found.Pnp777 (zs)
open Found.Pnp968 (cvpZ cvp_enc cf_cvp)
open Found.Pnp679 (Circ rdW rdV accC evalC)

abbrev T : List Bool -> Prop := fun _ => True

theorem gr_step (c : Nat -> List Bool -> Bool) (r : Nat) (p : List Bool) :
    gr c (r + 1) p = gr c r (p ++ [c r (p ++ [true])]) := by
  show (match c r (p ++ [true]) with
    | true => gr c r (p ++ [true])
    | false => gr c r (p ++ [false])) = _
  cases c r (p ++ [true]) <;> rfl

theorem gr_congr (c c' : Nat -> List Bool -> Bool) (h : forall r p, c r p = c' r p) :
    forall (k : Nat) (p : List Bool), gr c k p = gr c' k p
  | 0, _ => rfl
  | k + 1, p => by
    rw [gr_step, gr_step, h k (p ++ [true])]
    exact gr_congr c c' h k _

theorem asg_rdW : forall (l : List Bool) (i : Nat), Found.Pnp191.asg l i = rdW l i
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, i + 1 => asg_rdW l i

theorem accC_congr (x x' : Nat -> Bool) (h : forall i, x i = x' i) :
    forall (vs : List Bool) (C : Circ), accC x vs C = accC x' vs C
  | _, [] => rfl
  | vs, g :: C => by
    have e : Found.Pnp314.evV (rdV x vs) g = Found.Pnp314.evV (rdV x' vs) g :=
      Found.Pnp754.evV_congr _ _ (fun v => by cases v with
        | inl i => exact h i
        | inr _ => rfl) g
    show accC x (vs ++ [Found.Pnp314.evV (rdV x vs) g]) C = accC x' (vs ++ [Found.Pnp314.evV (rdV x' vs) g]) C
    rw [e]
    exact accC_congr x x' h _ C

theorem cmpl_tr : forall r : Nat, cmpl (tr r) = zs r
  | 0 => rfl
  | r + 1 => by
    show cmpl (true :: tr r) = false :: zs r
    rw [cmpl_cons, cmpl_tr r]
    rfl

def cD (d : List Bool) (r : Nat) (p : List Bool) : Bool := cvpZ (enc (padF p r) d)

theorem cD_enc (C : Circ) (o : Nat) (r : Nat) (p : List Bool) : cD (Found.Pnp760.encD C o) r p = cOf C o r p := by
  show cvpZ (enc (padF p r) (Found.Pnp760.encD C o)) = rdW (evalC (Found.Pnp191.asg (padF p r)) C) o
  rw [cvp_enc]
  show rdW (accC (rdW (padF p r)) [] C) o = rdW (accC (Found.Pnp191.asg (padF p r)) [] C) o
  rw [accC_congr (rdW (padF p r)) (Found.Pnp191.asg (padF p r)) (fun i => (asg_rdW _ i).symm) [] C]

/-- The walk state: the description, the steps to go in unary, the prefix. -/
def SS (d : List Bool) (r : Nat) (p : List Bool) : List Bool := enc d (enc (tr r) p)

def tS (s : List Bool) : List Bool := dp 1 (fET (sET s))
def pS (s : List Bool) : List Bool := sET (sET s)
def qS (s : List Bool) : List Bool := enc (cmpl (tS s) ++ (true :: (pS s ++ [true]))) (fET s)

def stG (s : List Bool) : List Bool := enc (fET s) (enc (tS s) (pS s ++ [cvpZ (qS s)]))

theorem stG_val (d : List Bool) (r : Nat) (p : List Bool) :
    stG (SS d (r + 1) p) = SS d r (p ++ [cD d r (p ++ [true])]) := by
  have e1 : fET (SS d (r + 1) p) = d := fET_enc _ _
  have e2 : sET (SS d (r + 1) p) = enc (tr (r + 1)) p := sET_enc _ _
  have eT : tS (SS d (r + 1) p) = tr r := by
    show dp 1 (fET (sET (SS d (r + 1) p))) = tr r
    rw [e2, fET_enc]
    show dp 0 (tr r) = tr r
    exact Found.Pnp1047.dp0 (tr r)
  have eP : pS (SS d (r + 1) p) = p := by
    show sET (sET (SS d (r + 1) p)) = p
    rw [e2, sET_enc]
  show enc (fET (SS d (r + 1) p)) (enc (tS (SS d (r + 1) p))
      (pS (SS d (r + 1) p) ++ [cvpZ (enc (cmpl (tS (SS d (r + 1) p)) ++ (true :: (pS (SS d (r + 1) p) ++ [true])))
        (fET (SS d (r + 1) p)))])) = _
  rw [e1, eT, eP, cmpl_tr]
  rfl

theorem iter_stG (d : List Bool) : forall (k : Nat) (p : List Bool), iterL stG k (SS d k p) = SS d 0 (gr (cD d) k p)
  | 0, _ => rfl
  | k + 1, p => by
    show iterL stG k (stG (SS d (k + 1) p)) = _
    rw [stG_val, iter_stG d k, gr_step]

theorem iter_shape (d : List Bool) : forall (i k : Nat) (p : List Bool),
    Exists fun p' : List Bool => p'.length = p.length + i /\ iterL stG i (SS d (i + k) p) = SS d k p'
  | 0, k, p => ⟨p, rfl, by rw [Nat.zero_add]; rfl⟩
  | i + 1, k, p => by
    have e : i + 1 + k = i + k + 1 := Nat.add_right_comm i 1 k
    obtain ⟨p', hl, hp⟩ := iter_shape d i k (p ++ [cD d (i + k) (p ++ [true])])
    refine ⟨p', ?_, ?_⟩
    · rw [hl, Found.Pnp650.len_app]
      exact Nat.add_right_comm p.length 1 i
    · show iterL stG i (stG (SS d (i + 1 + k) p)) = _
      rw [e, stG_val]
      exact hp

def x0W (z : List Bool) : List Bool := SS (fET z) (sET z).length []

def walkF (z : List Bool) : List Bool := sET (sET (iterL stG (sET z).length (x0W z)))

theorem len_arith (a n k i : Nat) (ha : a <= n) (hk : k + i <= n) :
    a + a + 2 + (k + k + 2 + i) <= 5 * n + 4 := by
  have hk' : k <= n := Nat.le_trans (Nat.le_add_right k i) hk
  have e1 : a + a + 2 + (k + k + 2 + i) = a + a + k + (k + i) + 4 := by lib_nat
  have e2 : n + n + n + n + 4 = 4 * n + 4 := by lib_nat
  rw [e1]
  refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ha ha) hk') hk) 4) ?_
  rw [e2]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right n (Nat.le_succ 4)) 4

theorem cf_tS : CompF T tS :=
  Found.Owf275.cf_dp2 T (fun _ => tr 1) (fun s => fET (sET s)) (Found.Owf274.cf_one T)
    (Found.Pnp1013.cf_fs sET fET cf_sET cf_fET) (fun _ => 1) (fun _ _ => rfl)

theorem cf_pS : CompF T pS := Found.Pnp1013.cf_fs sET sET cf_sET cf_sET

theorem cf_qS : CompF T qS :=
  Found.Owf274.cf_cons2 T _ _
    (Found.Owf274.cf_app2 T _ _ (cf_cmpl T tS cf_tS)
      (Found.Owf274.cf_app2 T (fun _ => [true]) (fun s => pS s ++ [true]) (Found.Pnp271.cf_const T [true])
        (Found.Owf274.cf_app2 T pS (fun _ => [true]) cf_pS (Found.Pnp271.cf_const T [true]))))
    cf_fET

theorem cf_stG : CompF T stG :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _ cf_tS
      (Found.Owf274.cf_app2 T pS (fun s => [cvpZ (qS s)]) cf_pS
        (cf_comp T T qS (fun z => [cvpZ z]) cf_qS cf_cvp (fun _ _ => True.intro))))

theorem cf_x0W : CompF T x0W :=
  Found.Owf274.cf_cons2 T _ _ cf_fET
    (Found.Owf274.cf_cons2 T _ _
      (cf_comp T T sET (fun y => tr y.length) cf_sET (Found.Owf222.cf_len _) (fun _ _ => True.intro))
      (Found.Owf222.cf_nil T))

theorem cf_iterW : CompF T (fun z => iterL stG (sET z).length (x0W z)) :=
  Found.Owf229.cf_iterG T T stG x0W (fun z => tr (sET z).length) (fun z => (sET z).length) cf_stG cf_x0W
    (cf_comp T T sET (fun y => tr y.length) cf_sET (Found.Owf222.cf_len _) (fun _ _ => True.intro))
    (fun _ _ => rfl) (.add (.mul (.c 5) .x) (.c 4)) (fun z _ i hi => by
      obtain ⟨k, hk⟩ := Found.Pnp765.le_ex i (sET z).length (Nat.le_of_lt hi)
      obtain ⟨p', hl, hp⟩ := iter_shape (fET z) i k []
      refine ⟨True.intro, ?_⟩
      have ex : x0W z = SS (fET z) (i + k) [] := by
        show SS (fET z) (sET z).length [] = _
        rw [hk]
      rw [ex, hp]
      show (enc (fET z) (enc (tr k) p')).length <= 5 * z.length + 4
      rw [Found.Owf140.enc_len, Found.Owf140.enc_len, Found.Owf147.tr_len, hl]
      refine len_arith _ _ _ _ (fET_le z) ?_
      show k + (0 + i) <= z.length
      rw [Nat.zero_add, Nat.add_comm k i, ← hk]
      exact sET_le z)

theorem cf_walk : CompF T walkF :=
  cf_comp T T _ pS cf_iterW cf_pS (fun _ _ => True.intro)

theorem walk_val (C : Circ) (o R : Nat) :
    walkF (enc (Found.Pnp760.encD C o) (tr R)) = gr (cOf C o) R [] := by
  have e1 : sET (enc (Found.Pnp760.encD C o) (tr R)) = tr R := sET_enc _ _
  have e0 : x0W (enc (Found.Pnp760.encD C o) (tr R)) = SS (Found.Pnp760.encD C o) R [] := by
    show SS (fET (enc (Found.Pnp760.encD C o) (tr R))) (sET (enc (Found.Pnp760.encD C o) (tr R))).length [] = _
    rw [fET_enc, e1, Found.Owf147.tr_len]
  show sET (sET (iterL stG (sET (enc (Found.Pnp760.encD C o) (tr R))).length
    (x0W (enc (Found.Pnp760.encD C o) (tr R))))) = _
  rw [e0, e1, Found.Owf147.tr_len, iter_stG]
  show sET (sET (enc _ (enc (tr 0) _))) = _
  rw [sET_enc, sET_enc]
  exact gr_congr _ _ (cD_enc C o) R []

end Found.Pnp1049

#print axioms Found.Pnp1049.gr_step
#print axioms Found.Pnp1049.gr_congr
#print axioms Found.Pnp1049.asg_rdW
#print axioms Found.Pnp1049.accC_congr
#print axioms Found.Pnp1049.cmpl_tr
#print axioms Found.Pnp1049.cD_enc
#print axioms Found.Pnp1049.stG_val
#print axioms Found.Pnp1049.iter_stG
#print axioms Found.Pnp1049.iter_shape
#print axioms Found.Pnp1049.len_arith
#print axioms Found.Pnp1049.cf_stG
#print axioms Found.Pnp1049.cf_walk
#print axioms Found.Pnp1049.walk_val
#print axioms Found.Pnp1049.cf_tS
#print axioms Found.Pnp1049.cf_pS
#print axioms Found.Pnp1049.cf_qS
#print axioms Found.Pnp1049.cf_x0W
#print axioms Found.Pnp1049.cf_iterW
