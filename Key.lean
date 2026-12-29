/- A finite certificate for randomized star search
   Yuanhongde Wang. Only the numerical and finite comparison layers. -/
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Finite certificates for randomized star search. -/
noncomputable section
namespace Star
open Real Finset

/-- Costs depending on the two visits and the second slot up to its next write.
X,Y,B are residual weights; R omits both slots and S is the later workload. -/
def pairCost (x y X Y B R S : ℝ) :=
  x*(X+B+R) + y*(X+Y+R) + S*Y

theorem inversion {x y X Y B R S : ℝ} (hy : 0 < y) (hxy : y < x)
    (hX : 0 ≤ X) (hY : X ≤ Y) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    pairCost y x Y X B R 0 + S*Y < pairCost x y X Y B R S ∨
    x*(X+B+R) + S*B ≤ pairCost x y X Y B R S ∨
    pairCost x x X X B R S ≤ pairCost x y X Y B R S := by
  unfold pairCost
  by_cases d : x*(X+B+R) + S*B ≤ x*(X+B+R) + y*(X+Y+R) + S*Y
  · exact Or.inr (Or.inl d)
  have h : y*(X+Y+R) < S*(B-Y) := by linarith
  have ht : 0 ≤ X+Y+R := by linarith
  have hb : 0 < B-Y := pos_of_mul_pos_right
    (lt_of_le_of_lt (mul_nonneg hy.le ht) h) hS
  by_cases sw : (x-y)*(B-Y) > y*(Y-X)
  · left; linarith
  right; right
  have g := mul_le_mul_of_nonneg_right (le_of_not_gt sw) ht
  have j := mul_le_mul_of_nonneg_right h.le (sub_nonneg.mpr hY)
  have r : (x-y)*(X+Y+R) ≤ S*(Y-X) := by
    apply le_of_mul_le_mul_right _ hb
    linarith
  linarith [mul_nonneg (show 0 ≤ x by linarith) (sub_nonneg.mpr hY)]

/-- For an arbitrary continuation, deletion or promotion; no stationarity. -/
theorem shortcut {x y X Y B T S : ℝ} (hy : 0 < y) (hxy : y < x)
    (hX : 0 ≤ X) (hY : X < Y) (hT : 0 ≤ T) (hS : 0 ≤ S)
    (cond : (x-y)*(B-Y) ≤ y*(Y-X)) :
    S*B < y*(T+Y)+S*Y ∨ x*(T+X)+S*X < y*(T+Y)+S*Y := by
  by_cases d : S*B < y*(T+Y)+S*Y
  · exact Or.inl d
  right
  have ht : 0 < T+Y := by linarith
  have h : y*(T+Y) ≤ S*(B-Y) := by linarith
  have hb : 0 < B-Y := pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos hy ht) h) hS
  have g := mul_le_mul_of_nonneg_right cond ht.le
  have j := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hY.le)
  have r : (x-y)*(T+Y) ≤ S*(Y-X) := by
    apply le_of_mul_le_mul_right _ hb
    linarith
  linarith [mul_pos (show 0 < x by linarith) (sub_pos.mpr hY)]

theorem reciprocal_test {b x y c : ℝ} (hb : 0 < b) (hy : 0 < y) (hx : y < x)
    (small : x ≤ 2*b) :
    (x-y)*((1/b-c)-(1/y-c)) ≤ y*((1/y-c)-(1/x-c)) := by
  have hxp : 0 < x := by linarith
  have h : 1/b ≤ 1/y + 1/x := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right small hy.le]
  linarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hx.le),
    div_mul_cancel₀ (1:ℝ) hy.ne', div_mul_cancel₀ (1:ℝ) hxp.ne']

def series (w : ℕ) (r : ℝ) := ∑ k ∈ range w, r^k
def rate (w : ℕ) (r : ℝ) := 1 + 2 * series w r / ((w:ℝ)*log r)

/-- Log lengths u(0)=0, u(1),...,u(n), with left padding by truncated subtraction. -/
def charge (w n : ℕ) (u : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ k ∈ range w, exp (u (i+1) - u (i+1-k))

theorem lagSum {u : ℕ → ℝ} {n k : ℕ} {L : ℝ} (hz : u 0 = 0) (hk : k ≤ n)
    (tail : ∀ i, n-k < i → i ≤ n → u i = L) :
    ∑ i ∈ range n, (u (i+1) - u (i+1-k)) = (k:ℝ)*L := by
  rw [sum_sub_distrib]
  have a := sum_range_add (fun i => u (i+1)) (n-k) k
  have b := sum_range_add (fun i => u (i+1-k)) k (n-k)
  rw [Nat.sub_add_cancel hk] at a
  rw [Nat.add_sub_of_le hk] at b
  have endsum : ∑ i ∈ range k, u (n-k+i+1) = (k:ℝ)*L := by
    rw [sum_congr (g:=fun _ => L) rfl (fun i hi => tail _ (by omega)
      (by have := mem_range.mp hi; omega))]
    simp
  have starts : ∑ i ∈ range k, u (i+1-k) = 0 := by
    apply sum_eq_zero
    intro i hi
    rw [show i+1-k = 0 by have := mem_range.mp hi; omega, hz]
  have mid : ∑ i ∈ range (n-k), u (k+i+1-k) = ∑ i ∈ range (n-k), u (i+1) := by
    exact sum_congr rfl fun i _ => by rw [show k+i+1-k = i+1 by omega]
  rw [a,b,endsum,starts,mid]
  ring

theorem column {u : ℕ → ℝ} {n k : ℕ} {L : ℝ} (hn : 0 < n)
    (hz : u 0 = 0) (hk : k ≤ n) (tail : ∀ i, n-k < i → i ≤ n → u i = L) :
    (n:ℝ) * exp (L / n) ^ k ≤ ∑ i ∈ range n, exp (u (i+1) - u (i+1-k)) := by
  let a := (k:ℝ) * (L / n)
  let d := fun i : ℕ => u (i+1) - u (i+1-k)
  have tangent (i : ℕ) : exp a * (d i - a + 1) ≤ exp (d i) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (d i - a)) (exp_pos a).le
    rw [← Real.exp_add, add_sub_cancel] at h
    exact h
  have t := sum_le_sum (s:=range n) fun i _ => tangent i
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, show ∑ i ∈ range n, d i = (k:ℝ)*L
    from lagSum hz hk tail] at t
  have eq : (k:ℝ)*L = (n:ℝ)*a := by
    dsimp [a]
    field_simp
  simp only [sum_const, card_range, nsmul_eq_mul, eq, sub_self, zero_add, mul_one] at t
  rw [← exp_nat_mul, mul_comm]
  exact t

theorem finiteBound {w n : ℕ} {u : ℕ → ℝ} {L K : ℝ} (hw : 2 ≤ w) (hn : w ≤ n)
    (hL : 0 < L) (hz : u 0 = 0) (tail : ∀ i, n-w < i → i ≤ n → u i = L)
    (lower : ∀ r : ℝ, 1 < r → K * log r ≤ series w r) :
    K * L ≤ charge w n u := by
  have pos : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast pos
  have hr : 1 < exp (L/n) := Real.one_lt_exp_iff.mpr (div_pos hL hnr)
  have h := mul_le_mul_of_nonneg_left (lower _ hr) hnr.le
  rw [log_exp, show (n:ℝ)*(K*(L/n)) = K*L by field_simp] at h
  apply h.trans
  unfold series charge
  rw [mul_sum, sum_comm (s:=range n)]
  exact sum_le_sum fun k hk => column pos hz (by have := mem_range.mp hk; omega)
    (fun i hi hi' => tail i (by have := mem_range.mp hk; omega) hi')

theorem phaseIntegral {r : ℝ} (hr : 1 < r) (w : ℕ) :
    (1:ℝ) + 2 * ((∫ z in (0:ℝ)..((w:ℝ)*log r), exp z) / (r-1)) /
      ((w:ℝ)*log r) = rate w r := by
  rw [integral_exp,exp_zero,exp_nat_mul,exp_log (by linarith : 0 < r),
    ← geom_sum_mul, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hr.ne')]
  rfl

/-- Remove an arbitrary additive constant at a fixed geometric mesh. -/
theorem discardConstant {a b d : ℝ}
    (h : ∀ N : ℕ, 0 < N → (N:ℝ)*a ≤ (N:ℝ)*b + d) : a ≤ b := by
  by_contra! lt
  obtain ⟨n,hn⟩ := exists_nat_gt (max 0 (d / (a-b)))
  have hn' := lt_of_le_of_lt (le_max_left _ _) hn
  have hp : 0 < n := by exact_mod_cast hn'
  have t := (div_lt_iff₀ (sub_pos.mpr lt)).mp (lt_of_le_of_lt (le_max_right _ _) hn)
  linarith [h n hp]

/-- Sharp coefficient from all finite-grid inequalities, including arbitrary
mesh-dependent boundary terms independent of the number of levels. -/
theorem extraction {w : ℕ} {K C : ℝ} (hw : 2 ≤ w) (hk : 0 < K)
    (grid : ∀ q : ℝ, 1 < q → ∃ d : ℝ, ∀ N : ℕ, 0 < N →
       2 * K * ((N:ℝ)*log q) ≤ (C-1)*w*N*(q-1)+d) :
    1 + 2*K/w ≤ C := by
  have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  let B := (C-1)*w
  have mesh (q : ℝ) (hq : 1 < q) : 2*K ≤ B*q := by
    obtain ⟨d,hd⟩ := grid q hq
    have h : 2*K*log q ≤ B*(q-1) := by
      apply discardConstant (d:=d)
      intro N hN
      dsimp [B]
      linarith [hd N hN]
    have qp : 0 < q := by linarith
    have t := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos qp)
      (show 0 ≤ 2*K by linarith)
    have a := mul_le_mul_of_nonneg_right (le_trans t h) qp.le
    rw [mul_assoc (2*K),sub_mul,one_mul,inv_mul_cancel₀ qp.ne'] at a
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hq)
    linarith
  have bp : 0 < B := by linarith [mesh 2 (by norm_num)]
  have bnd : 2*K ≤ B := by
    by_contra! bad
    have pos := div_pos (sub_pos.mpr bad) (show 0 < 2*B by linarith)
    have t := mesh (1+(2*K-B)/(2*B)) (by linarith)
    rw [mul_add, mul_one, show B*((2*K-B)/(2*B)) = (2*K-B)/2 by field_simp] at t
    linarith
  have := (div_le_iff₀ wp).mpr bnd
  linarith

/-- A pointwise finite witness suffices; the proof does not require existence
of an optimizer for an infinite-dimensional functional. -/
theorem gridCertificate {w : ℕ} {r C : ℝ} (hw : 2 ≤ w) (hr : 1 < r)
    (minimizes : ∀ s : ℝ, 1 < s → series w r / log r * log s ≤ series w s)
    (grid : ∀ q : ℝ, 1 < q → ∃ d : ℝ, ∀ N : ℕ, 0 < N →
      ∃ (n : ℕ) (u : ℕ → ℝ), w ≤ n ∧ u 0 = 0 ∧
      (∀ i, n-w < i → i ≤ n → u i = (N:ℝ)*log q) ∧
      2 * charge w n u ≤ (C-1)*w*N*(q-1)+d) :
    rate w r ≤ C := by
  have rp : 0 < r := by linarith
  have sp : 0 < series w r := by
    apply Finset.sum_pos
    · exact fun i _ => pow_pos rp i
    · exact ⟨0,mem_range.mpr (by omega)⟩
  have lr := Real.log_pos hr
  have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  unfold rate
  rw [show 2*series w r / ((w:ℝ)*log r) = 2*(series w r/log r)/w by field_simp]
  apply extraction hw (div_pos sp lr)
  intro q hq
  obtain ⟨d,hd⟩ := grid q hq
  refine ⟨d,fun N hN => ?_⟩
  obtain ⟨n,u,hn,hz,tail,b⟩ := hd N hN
  have t := finiteBound hw hn (mul_pos (show 0 < (N:ℝ) by exact_mod_cast hN)
    (Real.log_pos hq)) hz tail minimizes
  linarith

/- Prefix and suffix costs outside the local comparison are combined into E.
A family consists of (length word, cost) pairs, not labelled trajectories. -/
abbrev Family := Finset (List ℝ × ℝ)

def Repairs (A : Family) (D : ℝ) : Prop :=
  ∀ (p s : List ℝ) (x y c : ℝ), (p ++ x::y::s, c) ∈ A → y < x →
    y < D ∧ ((∃ d, d ≤ c ∧ (p ++ x::s, d) ∈ A) ∨
      ∃ X Y B R S E : ℝ, 0 < y ∧ 0 ≤ X ∧ X ≤ Y ∧ 0 ≤ R ∧ 0 ≤ S ∧
        c = E + pairCost x y X Y B R S ∧
        (p ++ y::x::s, E + (pairCost y x Y X B R 0 + S*Y)) ∈ A ∧
        (p ++ x::s, E + (x*(X+B+R) + S*B)) ∈ A ∧
        (p ++ x::x::s, E + pairCost x x X X B R S) ∈ A)

def score (D : ℝ) (l : List ℝ) := (l.map fun x => x-D).sum

theorem ofAdjacent (l : List ℝ)
    (good : ∀ p s x y, l = p ++ x::y::s → x ≤ y) : l.Pairwise (· ≤ ·) := by
  induction l with
  | nil => exact .nil
  | cons a l ih =>
    have t := ih fun p s x y e => good (a::p) s x y (by simp [e])
    refine List.pairwise_cons.mpr ⟨?_,t⟩
    cases l with
    | nil => simp
    | cons b s =>
      have h := good [] s a b rfl
      intro z hz
      rcases List.eq_or_mem_of_mem_cons hz with e|m
      · exact e.symm ▸ h
      · exact h.trans ((List.pairwise_cons.mp t).1 z m)

theorem sortFamily {A : Family} {D : ℝ} (h : Repairs A D) (ha : A.Nonempty) :
    ∃ a ∈ A, a.1.Pairwise (· ≤ ·) ∧ ∀ b ∈ A, a.2 ≤ b.2 := by
  classical
  obtain ⟨m,hm,low⟩ := exists_min_image A Prod.snd ha
  let F := A.filter (fun v => v.2 = m.2)
  obtain ⟨⟨l,c⟩,hl,high⟩ := exists_max_image F (fun v => score D v.1)
    ⟨m,mem_filter.mpr ⟨hm,rfl⟩⟩
  obtain ⟨mem,eq⟩ := mem_filter.mp hl
  change c = m.2 at eq
  have best (b) (hb : b ∈ A) : c ≤ b.2 := eq ▸ low b hb
  have tie (v : List ℝ) (d) (hv : (v,d) ∈ A) (hd : d ≤ c) : score D v ≤ score D l :=
    high (v,d) (mem_filter.mpr ⟨hv,(le_antisymm hd (best _ hv)).trans eq⟩)
  refine ⟨(l,c),mem,ofAdjacent l ?_,best⟩
  intro p s x y e
  by_contra! lt
  subst l
  obtain ⟨yd,alts⟩ := h p s x y c mem lt
  have del (d : ℝ) (hd : d ≤ c) (hd' : (p ++ x::s,d) ∈ A) : False := by
    have w := tie _ _ hd' hd
    simp only [score,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at w
    linarith
  rcases alts with ⟨d,hd,hd'⟩ | ⟨X,Y,B,R,S,E,hy,hx,hxy,hr,hs,hc,hsw,hde,hup⟩
  · exact del d hd hd'
  rcases inversion (B:=B) hy lt hx hxy hr hs with sw|de|up
  · have z := best _ hsw
    dsimp only at z
    linarith
  · exact del _ (by rw [hc]; exact add_le_add_right de _) hde
  · have w := tie _ _ hup (by rw [hc]; exact add_le_add_right up _)
    simp only [score,List.map_append,List.map_cons,List.sum_append,List.sum_cons] at w
    linarith

/-- The same deleted-visit comparison excludes a flat pair at an
interior optimum when the derivative of the residual weight is -g. -/
theorem tieGap {y T Y B S g : ℝ}
    (hy : 0 < y) (ht : 0 ≤ T) (hY : 0 < Y) (hS : 0 ≤ S)
    (keep : y*(T+Y)+S*Y ≤ S*B) (stat : T+Y = (y+S)*g) :
    y*g < B-Y := by
  have hg : 0 < g := pos_of_mul_pos_right (by linarith : 0 < (y+S)*g) (by linarith)
  by_contra! bad
  have h := mul_le_mul_of_nonneg_left bad hS
  linarith [mul_pos (mul_pos hy hy) hg, congrArg (fun t : ℝ => y*t) stat]

def moment (w : ℕ) (r : ℝ) := ∑ i ∈ range w, (i:ℝ) * r^i

theorem supports {w : ℕ} {r : ℝ} (hr : 1 < r) (stationary : moment w r * log r = series w r)
    (s : ℝ) (hs : 1 < s) : series w r / log r * log s ≤ series w s := by
  have rp : 0 < r := by linarith
  have sp : 0 < s := by linarith
  have bound (i : ℕ) : r^i + ((i:ℝ)*r^i) * (log s - log r) ≤ s^i := by
    have h := add_one_le_exp ((i:ℝ)*log s - (i:ℝ)*log r)
    rw [Real.exp_sub,exp_nat_mul,exp_nat_mul,exp_log rp,exp_log sp] at h
    have t := (le_div_iff₀ (pow_pos rp i)).mp h
    linarith
  have b := sum_le_sum (s:=range w) fun i _ => bound i
  rw [sum_add_distrib,← Finset.sum_mul] at b
  change series w r + moment w r * (log s-log r) ≤ series w s at b
  rw [← stationary,mul_div_cancel_right₀ _ (log_pos hr).ne']
  linarith

theorem certificateAtRoot {w : ℕ} {r C : ℝ} (hw : 2 ≤ w) (hr : 1 < r)
    (root : moment w r * log r = series w r)
    (grid : ∀ q : ℝ, 1 < q → ∃ d : ℝ, ∀ N : ℕ, 0 < N →
      ∃ (n : ℕ) (u : ℕ → ℝ), w ≤ n ∧ u 0 = 0 ∧
      (∀ i, n-w < i → i ≤ n → u i = (N:ℝ)*log q) ∧
      2 * charge w n u ≤ (C-1)*w*N*(q-1)+d) :
    (1:ℝ) + 2 * ((∫ z in (0:ℝ)..((w:ℝ)*log r), exp z) / (r-1)) /
      ((w:ℝ)*log r) ≤ C := by
  rw [phaseIntegral hr]
  exact gridCertificate hw hr (supports hr root) grid

/-- Bracket the supporting tangent in log coordinates, independently of
any probabilistic search assumptions. -/
theorem existsRoot {w : ℕ} (hw : 2 ≤ w) :
    ∃ r : ℝ, 1 < r ∧ moment w r * log r = series w r := by
  let f (t : ℝ) := moment w (exp t) * t - series w (exp t)
  have hc : Continuous f := by
    unfold f moment series
    exact ((continuous_finsetSum _ (fun i _ =>
      continuous_const.mul (continuous_exp.pow i))).mul continuous_id).sub
      (continuous_finsetSum _ (fun i _ => continuous_exp.pow i))
  have neg : f 0 < 0 := by
    have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
    simp [f, series, wp]
  have pos : 0 ≤ f 2 := by
    let a (k : ℕ) := (k:ℝ) * exp 2 ^ k * 2 - exp 2 ^ k
    have he : f 2 = ∑ k ∈ range w, a k := by
      simp only [f, series, moment, Finset.sum_mul, sum_sub_distrib, a]
    rw [he, ← Nat.add_sub_of_le hw, sum_range_add]
    apply add_nonneg
    · norm_num [a, sum_range_succ]
      linarith [add_one_le_exp (2:ℝ)]
    · apply sum_nonneg
      intro i _
      have h : 1 ≤ ((↑(2+i):ℝ) * 2) := by push_cast; linarith [(Nat.cast_nonneg (α:=ℝ) i)]
      dsimp [a]
      linarith [mul_le_mul_of_nonneg_right h (pow_pos (exp_pos 2) (2+i)).le]
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 2 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f 2) from ⟨neg.le,pos⟩)
  have ht' : 0 < t := lt_of_le_of_ne ht.1 (fun h => neg.ne (h.symm ▸ he))
  refine ⟨exp t, one_lt_exp_iff.mpr ht', ?_⟩
  rw [log_exp]
  exact sub_eq_zero.mp he

/-- A single ratio for each w, before choosing any competing coefficient.
The grid hypothesis remains explicit: it is not a strategy definition. -/
theorem uniformCertificate {w : ℕ} (hw : 2 ≤ w) :
    ∃ r : ℝ, 1 < r ∧ (∀ s : ℝ, 1 < s → rate w r ≤ rate w s) ∧
      (∀ C : ℝ, (∀ q : ℝ, 1 < q → ∃ d : ℝ, ∀ N : ℕ, 0 < N →
        ∃ (n : ℕ) (u : ℕ → ℝ), w ≤ n ∧ u 0 = 0 ∧
        (∀ i, n-w < i → i ≤ n → u i = (N:ℝ)*log q) ∧
        2 * charge w n u ≤ (C-1)*w*N*(q-1)+d) → rate w r ≤ C) := by
  obtain ⟨r,hr,root⟩ := existsRoot hw
  refine ⟨r,hr,?_,fun _ grid => gridCertificate hw hr (supports hr root) grid⟩
  intro s hs
  have wp : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have lr := log_pos hr
  have ls := log_pos hs
  have h := supports hr root s hs
  unfold rate
  apply add_le_add_right
  field_simp at h ⊢
  linarith

#print axioms existsRoot
#print axioms uniformCertificate
#print axioms inversion
#print axioms shortcut
#print axioms reciprocal_test
#print axioms ofAdjacent
#print axioms sortFamily
#print axioms tieGap
#print axioms lagSum
#print axioms column
#print axioms finiteBound
#print axioms phaseIntegral
#print axioms discardConstant
#print axioms extraction
#print axioms gridCertificate
#print axioms supports
#print axioms certificateAtRoot
end Star
end
