# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kade–Cotellucci’s determinant conjecture for the arrow-reflecting square-box six-vertex model (q = p)

## Original statement

    Does Kade and Cotellucci’s determinant identity hold for every box size $M\in\mathbb N$ and every choice of complex parameters satisfying the assumptions below? Take the square box with $2M$ horizontal and $2M$ vertical spectral lines and arrow-reflecting walls. The lines carry $x_1,x_1^{-1},\ldots,x_M,x_M^{-1}$ from top to bottom and $y_1,y_1^{-1},\ldots,y_M,y_M^{-1}$ from left to right. The partition function $Z_M(x\mid y)$ sums, over all arrow assignments on the line segments, the product of all crossing and wall weights.
    
    With $a,b,c$ as below, the first display defines the functions in Kade and Cotellucci’s proposed identity in the second display.
    
    $$
    \begin{aligned}
    W(x,y)&=a(xy)a(1/(xy))a(x/y)a(y/x),\\
    F^{LU}(x)&=b(x\xi_L)b(xp/\xi_U)+b(x/(p\xi_L))b(x\xi_U),\\
    F^{DR}(y)&=b(y\xi_D)b(yp/\xi_R)+b(y/(p\xi_D))b(y\xi_R).
    \end{aligned}
    $$
    
    $$
    Z_M(x\mid y)=
    \frac{\displaystyle\prod_{i,j=1}^{M}(x_i/y_j-y_j/x_i)W(x_i,y_j)}
         {\displaystyle\prod_{1\le i<j\le M}(x_j/x_i-x_i/x_j)(y_i/y_j-y_j/y_i)}
    \det\left[
    \frac{c^2 a(x_i y_j)a(1/(x_i y_j))F^{LU}(x_i)F^{DR}(y_j)}
         {(x_j/y_i-y_i/x_j)W(x_i,y_j)}
    \right]_{i,j=1}^{M}.
    $$

## Source or original work

    Moritz Kade, Integrable systems: From the ice rule to supersymmetric fishnet Feynman diagrams, doctoral dissertation, arXiv:2509.03416v1 (2025), DOI 10.18452/33769. §2.3, Eq. (2.38), printed p. 17 (PDF p. 33). The arrow-reflecting weights and traces are in §2.3.1, Eqs. (2.39)–(2.40b), printed p. 18 (PDF p. 34).

## Definitions and assumptions

    Use $q=p$ in the wall weights (2.39) and trace functions (2.40a)–(2.40b), following the convention recorded in TrureTuring issue #10444. The parameters $p$, $\xi_L,\xi_U,\xi_R,\xi_D$ and all $x_i,y_j$ are nonzero complex numbers. The crossing weights, with $t$ the horizontal spectral parameter divided by the vertical one, are
    
    $$
    a(t)=pt-\frac{1}{pt},\qquad b(t)=t-\frac{1}{t},\qquad c=p-\frac{1}{p}.
    $$
    
    Order the four arrows as left, right, top, bottom, and read their directions in absolute coordinates. Weight $a(t)$ belongs to $(\rightarrow,\rightarrow,\uparrow,\uparrow)$ and its full reversal. Weight $b(t)$ belongs to $(\leftarrow,\leftarrow,\uparrow,\uparrow)$ and its full reversal. Weight $c$ belongs to $(\rightarrow,\leftarrow,\uparrow,\downarrow)$ and its full reversal. All other tuples have zero weight.
    
    For a paired horizontal line $x,x^{-1}$, read the arrows at $L,R$ from top to bottom. For a paired vertical line $y,y^{-1}$, read the arrows at $U,D$ from left to right. The wall weights for the listed arrow pairs are as follows. Other pairs have zero weight.
    
    $$
    \begin{array}{c|cc}
     & \text{first pair} & \text{second pair}\\ \hline
     L & (\rightarrow,\leftarrow): b(x\xi_L) & (\leftarrow,\rightarrow): b(x/(p\xi_L))\\
     R & (\leftarrow,\rightarrow): b(x\xi_R) & (\rightarrow,\leftarrow): b(xp/\xi_R)\\
     U & (\downarrow,\uparrow): b(y\xi_U) & (\uparrow,\downarrow): b(yp/\xi_U)\\
     D & (\uparrow,\downarrow): b(y\xi_D) & (\downarrow,\uparrow): b(y/(p\xi_D))
    \end{array}
    $$
    
    The printed denominators impose the following further conditions. All indices range from $1$ to $M$.
    
    $$
    \begin{aligned}
    x_j/y_i-y_i/x_j &\ne 0 &&\text{for all }i,j,\\
    W(x_i,y_j)&\ne 0 &&\text{for all }i,j,\\
    (x_j/x_i-x_i/x_j)(y_i/y_j-y_j/y_i)&\ne 0 &&\text{for }i<j.
    \end{aligned}
    $$
    
    At $M=0$, use the empty products, the empty arrow assignment, and determinant $1$ for the empty matrix.
