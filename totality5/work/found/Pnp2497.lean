/-
  T330 piece 2497. found/Pnp2497 -- W37 tool (cc), step 6: the mod-3 part of a depth-2 MOD_6 formula over F_3.
  Walls avoided: W47 (target AND, not IP), W38/B6 (no gate is approximated: over F_3 a parity of literals is exactly
  2 + eps chi_S), W8 (support size, not degree).
  Over F_3 (Pnp2466-2469), with literals read from x : Nat -> Bool: the parity of the count k + #{true literals} of a
  bottom gate is the two characters a2 + eps chi_S (emb_par), the count itself is a sum of 1 + 2|L| characters
  (sum_cL: a literal x_i is 2 + chi_i, its negation 2 + 2 chi_i), the mod-3 part [c != 0 mod 3] is the square of the
  count (Fermat, emb_nz3), and OR is a + b + 2ab (emb_or3). So a bottom MOD_6 gate is a sum of 2 + 3(1 + 2|L|)^2
  characters, and the mod-3 part of a top MOD_6 gate, the square of k0 plus the sum of the bottom gates, is a sum of
  (1 + sum_g (2 + 3(1 + 2|L_g|)^2))^2 characters. If it computes AND_n then that number is at least 2^n (m3_and).
    * fz, cz, lvF, cntF, BGF, gvF, litC, cL, pF, gF, topL, wt3;
    * cz_m3, emb_nz3, par_consF, m3_consF, pm_lv, pm_par, emb_par, emb_lv, cz_add, cz_cons, sum_cL, cK, sum_cK, z_one, z_zero, sum_pF, emb_or3,
      sum_gF, sumB, topM, gFs, VG3, sum_gFs, sum_top, len_app', len_cL, len_gF, len_gFs, m3_and.
  CIC dependence: none.
-/
import found.Pnp2496
import found.Pnp2471
import lib.Semi
namespace Found.Pnp2497
set_option autoImplicit false
open Found.Pnp2466
open Found.Pnp2466.Z3
open Found.Pnp2467 (prodL len_prod xorS)
open Found.Pnp2468 (emb pm chiF chiF_nil chiF_xor ind chiF_ind indL epsL VL pm_xor emb_pm andB andF emb_and tab_and
  tab_congr tab)
open Found.Pnp2469 (E scale sumF sumF_app sumF_scale sumF_prod tab_sumF len_scale chiE)
open Found.Pnp2492 (S3)
open Found.Pnp2493 (addS nzB)
open Found.Pnp2496 (par m3 Lit par_add m3_add)

def fz : S3 -> Z3
  | .s0 => a0
  | .s1 => a1
  | .s2 => a2

/-- A natural number in F_3. -/
def cz : Nat -> Z3
  | 0 => a0
  | N + 1 => zadd (cz N) a1

theorem cz_m3 : forall N : Nat, cz N = fz (m3 N)
  | 0 => rfl
  | N + 1 => by
    show zadd (cz N) a1 = fz (addS (m3 N) .s1)
    rw [cz_m3 N]; cases m3 N <;> rfl

/-- **Fermat**: [N != 0 mod 3] is the square of N in F_3. -/
theorem emb_nz3 (N : Nat) : emb (nzB (m3 N)) = zmul (cz N) (cz N) := by
  rw [cz_m3]; cases m3 N <;> rfl

def lvF (x : Nat -> Bool) (l : Lit) : Bool := cond l.1 (x l.2) (!(x l.2))

def cntF (x : Nat -> Bool) : List Lit -> Nat
  | [] => 0
  | l :: L => cond (lvF x l) (cntF x L + 1) (cntF x L)

abbrev BGF := Prod (List Lit) Nat

def gvF (g : BGF) (x : Nat -> Bool) : Bool := par (g.2 + cntF x g.1) || nzB (m3 (g.2 + cntF x g.1))

theorem par_consF (x : Nat -> Bool) (l : Lit) (L : List Lit) : par (cntF x (l :: L)) = xor (lvF x l) (par (cntF x L)) := by
  show par (cond (lvF x l) (cntF x L + 1) (cntF x L)) = _
  cases lvF x l with
  | true => show (!(par (cntF x L))) = xor true (par (cntF x L)); cases par (cntF x L) <;> rfl
  | false => show par (cntF x L) = xor false (par (cntF x L)); cases par (cntF x L) <;> rfl

theorem pm_lv (x : Nat -> Bool) (l : Lit) : pm (lvF x l) = zmul (cond l.1 a1 a2) (pm (x l.2)) := by
  show pm (cond l.1 (x l.2) (!(x l.2))) = _
  cases l.1 <;> cases x l.2 <;> rfl

theorem pm_par (n : Nat) (x : Nat -> Bool) : forall L : List Lit, VL n L ->
    pm (par (cntF x L)) = zmul (epsL L) (chiF n (indL L) x)
  | [], _ => by show a1 = zmul a1 (chiF n (fun _ => false) x); rw [chiF_nil]; rfl
  | l :: L, hv => by
    rw [par_consF, pm_xor, pm_lv, pm_par n x L hv.2]
    show _ = zmul (zmul (cond l.1 a1 a2) (epsL L)) (chiF n (xorS (ind l.2) (indL L)) x)
    rw [chiF_xor, chiF_ind n l.2 x hv.1, Found.Pnp2468.z4]

def pF (g : BGF) : List (Prod Z3 (Nat -> Bool)) :=
  [(a2, E), (zmul (pm (par g.2)) (epsL g.1), indL g.1)]

theorem z_one (c : Z3) : zmul c a1 = c := by cases c <;> rfl
theorem z_zero (c : Z3) : zadd c a0 = c := by cases c <;> rfl

theorem sum_pF (n : Nat) (x : Nat -> Bool) (g : BGF) (hv : VL n g.1) : sumF n (pF g) x = emb (par (g.2 + cntF x g.1)) := by
  show zadd (zmul a2 (chiF n E x)) (zadd (zmul (zmul (pm (par g.2)) (epsL g.1)) (chiF n (indL g.1) x)) a0) = _
  rw [chiE, z_one, z_zero, emb_pm, par_add, pm_xor, pm_par n x g.1 hv]
  generalize pm (par g.2) = A; generalize epsL g.1 = B; generalize chiF n (indL g.1) x = C
  cases A <;> cases B <;> cases C <;> rfl

/-- The characters of a literal: 2 + sgn chi_i. -/
def litC (l : Lit) : List (Prod Z3 (Nat -> Bool)) := [(a2, E), (cond l.1 a1 a2, ind l.2)]

def cL : List Lit -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | l :: L => litC l ++ cL L

theorem emb_lv (n : Nat) (x : Nat -> Bool) (l : Lit) (h : l.2 < n) : sumF n (litC l) x = emb (lvF x l) := by
  show zadd (zmul a2 (chiF n E x)) (zadd (zmul (cond l.1 a1 a2) (chiF n (ind l.2) x)) a0) = _
  rw [chiE, z_one, z_zero, chiF_ind n l.2 x h, emb_pm, pm_lv]

theorem cz_add (k : Nat) : forall N : Nat, cz (k + N) = zadd (cz k) (cz N)
  | 0 => by show cz k = zadd (cz k) a0; rw [z_zero]
  | N + 1 => by
    show zadd (cz (k + N)) a1 = zadd (cz k) (zadd (cz N) a1)
    rw [cz_add k N]; generalize cz k = A; generalize cz N = B; cases A <;> cases B <;> rfl

theorem cz_cons (x : Nat -> Bool) (l : Lit) (L : List Lit) : cz (cntF x (l :: L)) = zadd (emb (lvF x l)) (cz (cntF x L)) := by
  show cz (cond (lvF x l) (cntF x L + 1) (cntF x L)) = _
  cases lvF x l with
  | true => show zadd (cz (cntF x L)) a1 = zadd a1 (cz (cntF x L)); cases cz (cntF x L) <;> rfl
  | false => show cz (cntF x L) = zadd a0 (cz (cntF x L)); cases cz (cntF x L) <;> rfl

theorem sum_cL (n : Nat) (x : Nat -> Bool) : forall L : List Lit, VL n L -> sumF n (cL L) x = cz (cntF x L)
  | [], _ => rfl
  | l :: L, hv => by
    show sumF n (litC l ++ cL L) x = _
    rw [sumF_app, emb_lv n x l hv.1, sum_cL n x L hv.2, cz_cons]

/-- The count k + #{true literals} as characters. -/
def cK (g : BGF) : List (Prod Z3 (Nat -> Bool)) := (cz g.2, E) :: cL g.1

theorem sum_cK (n : Nat) (x : Nat -> Bool) (g : BGF) (hv : VL n g.1) : sumF n (cK g) x = cz (g.2 + cntF x g.1) := by
  show zadd (zmul (cz g.2) (chiF n E x)) (sumF n (cL g.1) x) = _
  rw [chiE, z_one, sum_cL n x g.1 hv, cz_add]

theorem emb_or3 (a b : Bool) : emb (a || b) = zadd (zadd (emb a) (emb b)) (zmul a2 (zmul (emb a) (emb b))) := by
  cases a <;> cases b <;> rfl

def gF (g : BGF) : List (Prod Z3 (Nat -> Bool)) :=
  pF g ++ prodL (cK g) (cK g) ++ scale a2 (prodL (pF g) (prodL (cK g) (cK g)))

theorem sum_gF (n : Nat) (x : Nat -> Bool) (g : BGF) (hv : VL n g.1) : sumF n (gF g) x = emb (gvF g x) := by
  show sumF n (pF g ++ prodL (cK g) (cK g) ++ scale a2 (prodL (pF g) (prodL (cK g) (cK g)))) x =
    emb (par (g.2 + cntF x g.1) || nzB (m3 (g.2 + cntF x g.1)))
  rw [sumF_app, sumF_app, sumF_scale, sumF_prod n x (pF g), sumF_prod n x (cK g) (cK g), sum_pF n x g hv, sum_cK n x g hv,
    emb_or3, emb_nz3]

def sumB (x : Nat -> Bool) : List BGF -> Nat
  | [] => 0
  | g :: G => cond (gvF g x) (sumB x G + 1) (sumB x G)

/-- The mod-3 part of the top MOD_6 gate with constant k0. -/
def topM (G : List BGF) (k0 : Nat) (x : Nat -> Bool) : Bool := nzB (m3 (k0 + sumB x G))

def gFs : List BGF -> List (Prod Z3 (Nat -> Bool))
  | [] => []
  | g :: G => gF g ++ gFs G

def topL (G : List BGF) (k0 : Nat) : List (Prod Z3 (Nat -> Bool)) := (cz k0, E) :: gFs G

def VG3 (n : Nat) : List BGF -> Prop
  | [] => True
  | g :: G => VL n g.1 /\ VG3 n G

theorem sum_gFs (n : Nat) (x : Nat -> Bool) : forall G : List BGF, VG3 n G -> sumF n (gFs G) x = cz (sumB x G)
  | [], _ => rfl
  | g :: G, hv => by
    show sumF n (gF g ++ gFs G) x = cz (cond (gvF g x) (sumB x G + 1) (sumB x G))
    rw [sumF_app, sum_gF n x g hv.1, sum_gFs n x G hv.2]
    cases gvF g x with
    | true => show zadd a1 (cz (sumB x G)) = zadd (cz (sumB x G)) a1; cases cz (sumB x G) <;> rfl
    | false => show zadd a0 (cz (sumB x G)) = cz (sumB x G); cases cz (sumB x G) <;> rfl

theorem sum_top (n : Nat) (x : Nat -> Bool) (G : List BGF) (k0 : Nat) (hv : VG3 n G) :
    sumF n (prodL (topL G k0) (topL G k0)) x = emb (topM G k0 x) := by
  rw [sumF_prod]
  have e : sumF n (topL G k0) x = cz (k0 + sumB x G) := by
    show zadd (zmul (cz k0) (chiF n E x)) (sumF n (gFs G) x) = _
    rw [chiE, z_one, sum_gFs n x G hv, cz_add]
  rw [e]; exact (emb_nz3 _).symm

def wt3 : List BGF -> Nat
  | [] => 0
  | g :: G => 2 + 3 * ((1 + 2 * g.1.length) * (1 + 2 * g.1.length)) + wt3 G

theorem len_app' : forall P Q : List (Prod Z3 (Nat -> Bool)), (P ++ Q).length = P.length + Q.length
  | [], Q => (Nat.zero_add Q.length).symm
  | _ :: P, Q => by
    show (P ++ Q).length + 1 = P.length + 1 + Q.length
    rw [len_app' P Q]; generalize P.length = a; generalize Q.length = b; lib_nat

theorem len_cL : forall L : List Lit, (cL L).length = 2 * L.length
  | [] => rfl
  | l :: L => by
    show (litC l ++ cL L).length = 2 * (L.length + 1)
    rw [len_app', len_cL L]; show 2 + 2 * L.length = _; generalize L.length = a; lib_nat

theorem len_gF (g : BGF) : (gF g).length = 2 + 3 * ((1 + 2 * g.1.length) * (1 + 2 * g.1.length)) := by
  show (pF g ++ prodL (cK g) (cK g) ++ scale a2 (prodL (pF g) (prodL (cK g) (cK g)))).length = _
  rw [len_app', len_app', len_scale, len_prod, len_prod, len_prod]
  show 2 + (cL g.1).length.succ * (cL g.1).length.succ + 2 * ((cL g.1).length.succ * (cL g.1).length.succ) = _
  rw [len_cL]; generalize g.1.length = a; lib_nat

theorem len_gFs : forall G : List BGF, (gFs G).length = wt3 G
  | [] => rfl
  | g :: G => by
    show (gF g ++ gFs G).length = _
    rw [len_app', len_gF, len_gFs G]; rfl

/-- **The mod-3 part of a depth-2 MOD_6 formula computing AND_n has 2^n <= (1 + wt3 G)^2.** -/
theorem m3_and (n : Nat) (G : List BGF) (k0 : Nat) (hv : VG3 n G)
    (h : forall x : Nat -> Bool, topM G k0 x = andB n x) : 2 ^ n <= (1 + wt3 G) * (1 + wt3 G) := by
  have e1 : tab n (sumF n (prodL (topL G k0) (topL G k0))) = andT n := by
    rw [tab_congr n _ _ (fun x => by rw [sum_top n x G k0 hv, h x, emb_and]), tab_and]
  rw [tab_sumF] at e1
  have hl : (prodL (topL G k0) (topL G k0)).length = (1 + wt3 G) * (1 + wt3 G) := by
    rw [len_prod]
    show ((gFs G).length + 1) * ((gFs G).length + 1) = _
    rw [len_gFs, Nat.add_comm (wt3 G) 1]
  rw [← hl]
  exact and_rank n _ e1

end Found.Pnp2497

#print axioms Found.Pnp2497.cz_m3
#print axioms Found.Pnp2497.emb_nz3
#print axioms Found.Pnp2497.par_consF
#print axioms Found.Pnp2497.pm_lv
#print axioms Found.Pnp2497.pm_par
#print axioms Found.Pnp2497.z_one
#print axioms Found.Pnp2497.z_zero
#print axioms Found.Pnp2497.sum_pF
#print axioms Found.Pnp2497.emb_lv
#print axioms Found.Pnp2497.cz_add
#print axioms Found.Pnp2497.cz_cons
#print axioms Found.Pnp2497.sum_cL
#print axioms Found.Pnp2497.sum_cK
#print axioms Found.Pnp2497.emb_or3
#print axioms Found.Pnp2497.sum_gF
#print axioms Found.Pnp2497.sum_gFs
#print axioms Found.Pnp2497.sum_top
#print axioms Found.Pnp2497.len_app'
#print axioms Found.Pnp2497.len_cL
#print axioms Found.Pnp2497.len_gF
#print axioms Found.Pnp2497.len_gFs
#print axioms Found.Pnp2497.m3_and
