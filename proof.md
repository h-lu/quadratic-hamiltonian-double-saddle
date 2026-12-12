# 有限平面内二次 Hamilton 双鞍环的局部循环性

**定理**　设 $X_0=(H_y,-H_x)$ 是实平面二次向量场，$\Gamma$ 由两个不同的双曲鞍点和连接它们的两条异宿轨道组成，两条轨道首尾相接，形成有限平面内的单闭曲线。则存在 $X_0$ 在全体实二次向量场的十二维系数空间中的开邻域 $V$ 和 $\Gamma$ 在平面中的固定开邻域 $U$，使得对每个 $X\in V$，完全包含在 $U$ 中的极限环至多有两条。对每个这样的 $\Gamma$ 都能达到二，且两条极限环可以同时按 Hausdorff 距离趋于整个 $\Gamma$。

这里极限环指孤立周期轨道。Gavrilov 与 Iliev 在 [Perturbations of quadratic Hamiltonian two-saddle cycles](https://doi.org/10.1016/j.anihpc.2013.12.001) 的定理 1 中给出上界三，在附录 A 中给出达到二的例子，并在定理 5 后猜测精确上界为二。下文直接研究两个实过渡映射，独立证明上述局部结论。

**证明思路**　把周期条件写成两条递增曲线相交。若已知一个交点，就能用它约束参数，并证明在该交点左侧，两条曲线斜率相等时，斜率之比总沿同一方向穿过 $1$。三个交点会由 Rolle 定理给出两次这样的穿越。证明的关键是让这一论证对两个鞍点入口距离的任意比例都成立。

## 1　坐标与截面

两鞍点处的 Hamilton 函数值相同，减去此值。把两鞍点送到 $S_\pm=(0,\pm1)$。多项式 $H(0,y)$ 的次数至多为三，在 $\pm1$ 各至少有二重零点，故恒为零。写 $H=xG$，则 $G(0,y)$ 是 $y^2-1$ 的非零常数倍，常数非零由鞍点非退化保证。仿射变换引入的常数因子可并入时间变换，反转时间也不改变闭轨。作保持 $x=0$ 不动的剪切以消去 $G$ 的 $xy$ 项，得到

$$
 H_0=x(y^2-f(x)),\qquad f(x)=1+\frac{b_0}2x+\frac{c_0}3x^2 .
 \tag{1}
$$

在直线 $x=0$ 上有 $\dot y=1-y^2$。上鞍点的稳定流形和下鞍点的不稳定流形都沿此直线，因此有向双鞍环必含两点间的线段。另一弧在 $y^2=f(x)$ 上，必要时反射 $x$，使这条弧除端点外位于 $x>0$。沿上半弧 $\dot x=2xy>0$。弧在 $y=0$ 处经过 $x=\xi$，即 $f$ 的第一个正零点。该零点必为单根，否则弧上多出一个奇点。因此 $\dot y=\xi f'(\xi)<0$，下半弧回到 $S_-$。记环内区域为 $\Omega$，并置

$$
 \mathcal A=\iint_\Omega dx\,dy>0,\qquad
 \mathcal M=\iint_\Omega x\,dx\,dy>0 .
 \tag{2}
$$

对任意充分邻近的实二次场，由隐函数定理延拓两个鞍点，再用近恒等仿射变换把它们送回 $S_\pm$。此时两个分量都是 $1-y^2,x,xy,x^2$ 的线性组合。若第一分量为 $D(1-y^2)+A x+Bxy+C x^2$，则取新纵坐标 $y+mx$ 后，$x^2$ 的系数为 $C-Bm-Dm^2$。因基准处 $B=2$，可光滑选取小根令此系数为零。剪切后第二分量中 $1-y^2$ 的系数仍近于 $1$。两分量同时除以此系数，得到

$$
 \begin{aligned}
 P=\dot x&=d(1-y^2)+x(a+(2+w)y),\\
 Q=\dot y&=1-y^2+b x+c x^2+e xy .
 \end{aligned}
 \tag{3}
$$

基准值为 $a=e=d=w=0$，$(b,c)=(b_0,c_0)$。记 $X=(P,Q)$。六个参数可独立变化，所有邻域和估计均可依赖基准环。记 $L\lesssim R$ 表示 $|L|\le C R$，其中常数在所取邻域内统一，$\asymp$ 表示双向估计。

在 $y=0$ 上分别过 $(0,0)$ 和 $(\xi,0)$ 取两段小截面 $\Sigma,T$，各自用下列坐标

$$
 h(x)=\int_0^x Q(v,0)\,dv,\qquad
 k(x)=\int_\xi^x Q(v,0)\,dv .
 \tag{4}
$$

两者都朝环内增大。从 $\Sigma$ 到 $T$，上路按正时间经过 $S_+$ 附近，下路按逆时间经过 $S_-$ 附近。记各路入分界线在 $\Sigma$ 上的坐标为 $\sigma_\pm$，出分界线在 $T$ 上的坐标为 $p_\pm$，入、出均按该路的行进方向。由[带参数的稳定流形定理](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf)（Teschl，定理 9.6）和横截性，这四个坐标光滑依赖参数。记两路的过渡映射为

$$
 h=\sigma_j+s\ \longmapsto\ k=p_j+M_j(s),\qquad
 s>0,\quad M_j(0)=0,\quad j\in\{+,-\}.
 \tag{5}
$$

两映射在同一个小区间 $0<s<s_{\max}<1$ 上有定义，在 $s=0$ 处按连续延拓取值，见第 2 节。取 (4) 的好处是导数直接由散度给出。记各路的场为 $Y_+=X$、$Y_-=-X$，行进时间为 $\tau_j(s)$，沿该段轨道有

$$
 M_j'(s)=\exp\left(\int_0^{\tau_j(s)}\operatorname{div}Y_j\,dv\right)>0 .
$$

事实上，将截面切向量与 $Y_j$ 取行列式，行进时间的微分项与 $Y_j$ 平行而消失。两端的行列式分别为 $dh,dk$（逆时间时同取负号），比值由流的 Liouville 公式给出。

把两路重标为 $1,2$，使 $\sigma_1\ge\sigma_2$，相等时任选顺序。置

$$
 \delta=\sigma_1-\sigma_2,\qquad
 \Delta=p_1-p_2-\delta,\qquad t=h-\sigma_1,\quad u=t+\delta .
$$

闭合条件为

$$
 F(t)=p_1-p_2+M_1(t)-M_2(u)=0,\qquad t>0 .
 \tag{6}
$$

**固定邻域与闭合条件**　先在每个鞍点取小矩形，令局部稳定、不稳定流形为坐标轴。由双曲性，在足够小的矩形内，非零的不稳定坐标的绝对值严格增加，非零的稳定坐标的绝对值严格减少，坐标为零时保持零。环在每个矩形只用一条入半轴和一条出半轴。在矩形外用互不相交的窄流管覆盖两段正则弧，流管只在所选半轴的小横截口与矩形衔接，并分别经过 $\Sigma,T$。可先将流管略延入矩形，使这些开集覆盖整个环，且流管与另外两个半轴对应的横截口有正距离。

这些矩形和流管可随参数连续选取，正则流管内的时间坐标严格增加。由基准环的紧性，缩小参数邻域后，它们的并含有一个与参数无关的 $\Gamma$ 的开邻域。留在其中的周期轨道不能只在矩形内或只在正则流管内，也不能走向未选的出口。所以它必经两个指定扇区。基准时两路在 $\Sigma$ 上都是从 $x>0$ 一侧进入指定扇区，横截性保证相对于移动分界线的这一侧不变。故周期轨道在 $\Sigma$ 上同时满足 $h>\sigma_+$ 和 $h>\sigma_-$。沿一个回合的映射是上路映射与下路逆映射的复合，严格递增，故其周期点都是不动点。这样每条周期轨道给出一个不同的正根。反过来，式 (6) 的小正根使两段真实轨道在 $T$ 上相接，给出周期轨道。

给定任意充分小的 $\eta>0$，可再缩小固定开邻域在 $\Sigma$ 上的宽度和参数邻域，使其中周期轨道都满足 $0<t\le u<\eta$。这里仅需 $\sigma_\pm$ 在基准处为零且连续。由于前面的仿射变换也连续，回到原坐标时可先取闭包紧含于所选开邻域的更小邻域，再缩小系数邻域，从而得到原平面内的固定邻域。

## 2　鞍点过渡的一致估计

对第 $j$ 路所用时间方向的向量场，记鞍点特征值为 $\lambda_j>0$ 和 $-\mu_j<0$。令 $r_j=\mu_j/\lambda_j$，$q_j=r_j-1$，两路基准值均为 $r_j=1$。以下使用

$$
 L_j(s)=\log M_j'(s)=q_j\log s+\kappa_j+R_j(s),
 \qquad
 \left|(s\partial_s)^i\partial_\nu^\beta R_j(s)\right|
 \lesssim \sqrt{s}\quad (0\le i\le2,\ |\beta|\le2).
 \tag{7}
$$

其中 $\nu$ 表示全部参数，$\kappa_j$ 光滑。下面推导允许 $r_j$ 穿过 $1$ 的一致估计。

本节用 $(X,Y)$ 表示局部坐标，省略下标 $j$。在选定扇区内光滑拉直两条分界线，取两坐标均正，再作正的时间变换，方程成为

$$
 \dot X=X,\qquad \dot Y=-Y(r+A(X,Y)),\qquad A(0,0)=0 .
$$

两轴的不变性给出因子 $X,Y$。时间变换除去第一分量中 $X$ 的正系数。再把 $Y$ 换成

$$
 Y\exp\left(
 \int_0^Y\left(\frac{r}{r+A(0,v)}-1\right)\frac{dv}{v}
 +\int_0^X A(v,0)\frac{dv}{v}\right).
$$

两个被积函数在零点都光滑。新纵坐标的对数导数为 $-(r+A(X,Y))r/(r+A(0,Y))+A(X,0)$。在两轴上它都等于 $-r$，故偏差含有因子 $XY$。把小矩形的选定部分缩放为单位正方形后有

$$
 \dot X=X,\qquad \dot Y=-Y(r+XYG(X,Y)),\qquad r+XYG\ge m=\tfrac34 .
 \tag{8}
$$

从 $(e^{-T_0},1)$ 出发，时间 $v$ 取遍 $[0,T_0]$，则 $X=e^{v-T_0}$，$0<Y\le e^{-mv}$。令 $Z=\log Y+rv$，有

$$
 Z'=-e^{v-T_0}Y G(e^{v-T_0},Y),\qquad
 Y=e^{-rv+Z},\qquad Z(0)=0 .
$$

沿解，右端及对 $Z,T_0,\nu,v$ 的任意固定有限阶偏导均以

$$
 C(1+T_0)^N e^{v-T_0}e^{-mv}
$$

为界。这里取偏导时把 $Z$ 视为独立变量，每次对参数微分 $e^{-rv}$ 至多多出一个 $v$ 的因子。该界在 $[0,T_0]$ 上的积分为 $O((1+T_0)^N e^{-mT_0})$。对解按 $T_0,\nu$ 求导，最高阶导数满足线性方程，系数为右端对 $Z$ 的偏导，初值为零，其余项只含低阶导数。由 Gronwall 不等式逐阶归纳，各阶导数都有同一类积分界，允许改变 $N$。用原方程求含 $v$ 的导数，端点 $v=T_0$ 处也有此界。因此对移动端点应用链式法则后，$Z(T_0)$ 连同所需参数导数、$T_0$ 导数均为 $O(e^{-T_0/2})$。

写 $s_0=e^{-T_0}$，局部过渡即 $s_0^r\exp Z(T_0)$，而 $s_0\partial_{s_0}=-\partial_{T_0}$。前后的正则过渡在各自分界线处平移到零后，均形如 $v\mapsto v B(v,\nu)$，$B$ 光滑且 $B(0,\nu)>0$。复合后得到

$$
 M_j(s)=C_j s^{r_j}\exp W_j(s),\qquad C_j>0 ,
$$

其中 $W_j$ 满足 (7) 的余项界，且可多取一次 $s\partial_s$。事实上，入口正则因子取对数减去常数项后为 $O(s)$，出口相应项为 $O(s^{r_j})$，对参数求导至多再乘对数的有限次幂，因 $r_j>3/4$ 仍满足所需界。最后

$$
 L_j=(r_j-1)\log s+\log(C_jr_j)+W_j+
 \log\left(1+\frac{sW_j'}{r_j}\right),
$$

证明了 (7)，并给出 $M_j'>0$。因 $R_j(s)\to0$，$q_j,\kappa_j$ 及余项均由 $L_j$ 唯一决定。

## 3　二次场给出的参数控制

先保持 $+,-$ 的原标号。在 $d=0$ 时直线 $x=0$ 不变，故 $\sigma_+=\sigma_-=0$。在 $a=e=w=0$ 时，(3) 的 Hamilton 函数为

$$
 H_d=x\left(y^2-1-\frac b2 x-\frac c3 x^2\right)+d(y-y^3/3).
$$

两截面坐标 (4) 都等于 $-H_d$ 加上各自的常数，故 $M_\pm(s)=s$，$p_+-\sigma_+=p_--\sigma_-$，且 $\sigma_\pm=\mp2d/3$。由光滑性及 $d=0$ 时的消失，得到

$$
 \sigma_+-\sigma_-=d\left(-\tfrac43+o(1)\right),\qquad
 \delta\asymp |d| .
 \tag{9}
$$

还有第二个完全相消的情形。当 $a=e=d=0$ 时，反射 $(x,y)\mapsto(x,-y)$ 反转时间并逐点固定两截面，故两路映射相同。以下用

$$
 K=|a|+|e|+|w|\delta,\qquad B=|a|+|e|+|w| .
$$

若 $K=0$，由 (9) 必属上述两个情形之一，在共同定义域 $F$ 恒为零，无孤立周期轨道。下设 $K>0$。

**同一距离处的差**　两种相消和 (7) 的唯一性给出

$$
 \begin{aligned}
 |q_j|+|\kappa_j|+\sum_{i=0}^2 s^{i-1/2}|R_j^{(i)}(s)|
     &\lesssim B,\\
 |q_1-q_2|+|\kappa_1-\kappa_2|
  +\sum_{i=0}^2 s^{i-1/2}|R_1^{(i)}(s)-R_2^{(i)}(s)|
     &\lesssim K .
 \end{aligned}
 \tag{10}
$$

第一行由 $a=e=w=0$ 时各项消失得出。第二行先对 $a,e$ 用中值定理，再在 $a=e=0$ 上用差值在 $d=0$ 和 $w=0$ 时分别为零，二重积分混合偏导 $\partial_d\partial_w$，得到因子 $|dw|$。带权余项所需的导数界正是 (7)，其中 $s^2\partial_s^2=(s\partial_s)^2-s\partial_s$。只在固定的 $+,-$ 标号下作参数微分，再按需要交换两路。

**反向估计**　记 $q=q_1$，$\rho=q_1-q_2$。我们将用到

$$
 B\lesssim K+|q|,\qquad
 K\lesssim |\Delta|+|\rho|+|w|\delta .
 \tag{11}
$$

第一式来自 $\operatorname{div}X=a+w y+e x$。按各路的时间方向取迹，有

$$
 q_+=-\frac{a+w}{\lambda_+},\qquad
 q_-=\frac{a-w}{\lambda_-}.
$$

两个正特征值均近于 $2$，故用任一路的 $q_j$ 都能控制 $|w|\le |a|+C|q_j|$。当 $d=0$ 时由下三角线性化矩阵可读出 $\lambda_\pm=2+w\pm a$，所以

$$
 q_+-q_-=\frac{-4a}{(2+w)^2-a^2}.
$$

改变 $d$ 时，两个迹不变，特征值的倒数改变 $O(|d|)$。故上式的误差为 $O((|a|+|w|)|d|)$。吸收 $O(|ad|)$ 后结合 (9) 得 $|a|\lesssim|\rho|+|w|\delta$。

为控制 $e$，置 $\Delta_{+-}=p_+-p_--(\sigma_+-\sigma_-)$，它等于 $\Delta$ 或 $-\Delta$。在 $d=w=0$ 时，沿直线段从下鞍点走向上鞍点，沿上路出分界线到 $T$，在 $T$ 上从 $p_+$ 接到 $p_-$，最后沿下半弧对应的分界线到下鞍点。两条弧除端点外分别在上、下半平面，且在 $x>0$。由分界线的光滑延拓，这条顺时针简单闭曲线所围区域 $\Omega_\nu$ 的面积和一阶矩趋于 (2) 中的值。由 Green 公式，

$$
 -\Delta_{+-}=p_--p_+
 =\oint (Q\,dx-P\,dy)=\iint_{\Omega_\nu}(a+e x)\,dx\,dy .
$$

因此基准处 $\partial_a\Delta_{+-}=-\mathcal A$，$\partial_e\Delta_{+-}=-\mathcal M\ne0$。又因两种相消，$\Delta_{+-}$ 在 $a=e=0$ 时为 $O(|dw|)$。在小邻域内有 $|\partial_e\Delta_{+-}|\ge\mathcal M/2$。固定 $b,c,d,w$，对 $e,a$ 依次应用中值定理可得

$$
 \tfrac12\mathcal M |e|
 \le |\Delta_{+-}(a,e)-\Delta_{+-}(a,0)|
 \le |\Delta|+C(|a|+|w|\delta).
$$

结合对 $|a|$ 的控制便得到 (11)。这里既无需两条连接同时断开，也无需假设两个鞍点各自的迹非零。

## 4　一个交点对其左侧的约束

由 (10)，$|L_2(s)|\lesssim B(1+|\log s|)$，$|L_1(s)-L_2(s)|\lesssim K(1+|\log s|)$。缩小参数邻域使 $|q_j|<1/4$，则 $\exp L_j(s)\lesssim s^{-1/4}$。对指数函数用中值定理，得到可积的界

$$
 |M_1'(s)-M_2'(s)|\lesssim K s^{-1/2},\qquad
 |M_2'(s)-1|\lesssim B s^{-1/2}.
 \tag{12}
$$

因为 $M_j(0)=0$ 且导数可积，可从零积分。把 $M_2(u)$ 写成 $M_2(t)$ 加上从 $t$ 到 $u$ 的增量，在该段被积函数中减去 $1$，把恒等映射的增量 $\delta$ 并入 $\Delta$，得到

$$
 F(t)=\Delta+
 \int_0^t(M_1'(s)-M_2'(s))\,ds
 -\int_t^u(M_2'(s)-1)\,ds .
 \tag{13}
$$

设 $t_*>0$ 是一个根，$u_*=t_*+\delta<\eta$。将 (12) 用于 (13)，由 $\sqrt{u_*}-\sqrt{t_*}=\delta/(\sqrt{u_*}+\sqrt{t_*})$ 得

$$
 |\Delta|\lesssim K\sqrt{t_*}+B\,\frac{\delta}{\sqrt{u_*}} .
$$

代入 (11)，用 $\delta\le u_*$ 和 $B\lesssim K+|q|$，得到
$K\lesssim |\rho|+K\sqrt{u_*}+|q|\delta/\sqrt{u_*}$。
预先取 $\eta$ 充分小即可吸收含 $K\sqrt{u_*}$ 的项。对任意 $0<t\le t_*$，置

$$
 u=t+\delta,\qquad z=\frac{t}{u}\in(0,1],\qquad 1-z=\frac{\delta}{u}.
$$

因 $\delta/\sqrt{u_*}\le\delta/\sqrt u$，得到贯穿整个区间的估计

$$
 \boxed{\displaystyle K\lesssim|\rho|+|q|(1-z)\sqrt u .}
 \tag{14}
$$

这个约束利用了一个真实交点。特别是当 $\rho=0$ 时，正则部分的差还受到 $|q|(1-z)\sqrt u$ 的控制。

## 5　斜率相等时的穿越方向

在 $0<t\le t_*$ 上，$F'(t)=0$ 等价于 $\Phi(t)=0$，其中

$$
 \begin{aligned}
 \Phi(t)&=\log\frac{M_1'(t)}{M_2'(u)}
       =\rho\log u+q\log z+E(t),\\
 E(t)&=\kappa_1-\kappa_2+R_1(t)-R_2(u).
 \end{aligned}
 \tag{15}
$$

先在同一自变量 $t$ 处作差，再估计第二路从 $t$ 到 $u$ 的变化。式 (10) 给出

$$
 \begin{aligned}
 |R_2(t)-R_2(u)|
 &\lesssim B(\sqrt u-\sqrt t)\le B\sqrt u(1-z),\\
 t|R_2'(t)-R_2'(u)|
 &\lesssim B t\int_t^u s^{-3/2}\,ds
 =2B\sqrt t(1-\sqrt z).
 \end{aligned}
$$

第二行在 $t\ll u$ 时仍保留因子 $\sqrt t$。与 (10)、(11)、(14) 合并可得

$$
 \begin{aligned}
 |E(t)|&\lesssim K+B\sqrt u(1-z)
       \lesssim |\rho|+|q|(1-z)\sqrt u,\\
 |t E'(t)|&\lesssim \sqrt t\,(K+B(1-z))
       \lesssim \sqrt t\,\big(|\rho|+|q|(1-z)\big).
 \end{aligned}
 \tag{16}
$$

若 $\Phi(t)=0$，则

$$
 |\rho|\,|\log u|
 \le |q|\,|\log z|+C|\rho|+C|q|(1-z)\sqrt u .
$$

取 $\eta$ 更小以吸收 $C|\rho|$。乘以 $\sqrt z$，利用

$$
 \sqrt z\,|\log z|\le1-z\qquad(0<z\le1)
$$

即写 $z=e^{-2v}$ 后的 $v\le\sinh v$，得到

$$
 |\rho|\sqrt z\lesssim\frac{|q|(1-z)}{|\log u|}.
 \tag{17}
$$

如果 $q(1-z)=0$，则 (17) 给出 $\rho=0$，继而 (14) 给出 $K=0$，矛盾。这也处理了 $\delta=0$ 或 $q=0$ 的情形。其余情形对 (15) 求导，

$$
 t\Phi'(t)=\rho z+q(1-z)+tE'(t).
$$

在每个 $\Phi$ 的零点，由 (16)、(17)、$\sqrt t=\sqrt u\sqrt z$ 及 $z\le\sqrt z$ 得

$$
 |\rho z|+|tE'(t)|
 \lesssim \left(\frac1{|\log u|}+\sqrt u\right)|q|(1-z).
 \tag{18}
$$

统一选取 $\eta$ 使右端连同隐含常数小于 $|q|(1-z)/2$。于是每个零点均为单零点，且 $\Phi'$ 的符号都是 $q$ 的符号。连续可微函数不可能在同一区间有两个这样的零点，因为相邻单零点的穿越方向必相反。因此 $F'$ 在 $(0,t_*]$ 上至多有一个零点。

若有三个不同的根 $0<t_1<t_2<t_3$ 且 $t_3+\delta<\eta$，取 $t_*=t_3$，Rolle 定理就在 $(t_1,t_2)$ 和 $(t_2,t_3)$ 各给出一个 $F'$ 的零点，矛盾。所有小量的选择都在整个参数邻域内统一。结合第 1 节的固定邻域构造和 $K=0$ 的情形，这就证明了定理的上界。

## 6　每个基准环都能同时产生两条极限环

固定 $(b,c)=(b_0,c_0)$。在 (3) 中取

$$
 a=\varepsilon,\qquad w=-3\varepsilon,\qquad d=-\varepsilon,\qquad
 |e|\le D\varepsilon,\qquad
 D>\mathcal A/\mathcal M,\quad \varepsilon>0 .
 \tag{19}
$$

这里 $D$ 为固定常数。由 (9) 的光滑分解，第 1 路是上路。结合第 3 节的迹公式，一致地有

$$
 \delta=\tfrac43\varepsilon+O(\varepsilon^2),\qquad
 q_1=\varepsilon+O(\varepsilon^2),\qquad
 q_2=2\varepsilon+O(\varepsilon^2).
 \tag{20}
$$

先把 $e$ 调到使 $F$ 的连续延拓满足

$$
 F(0)=\varepsilon^5 .
 \tag{21}
$$

事实上 $\Delta=\Delta_{+-}=-\mathcal A\varepsilon-\mathcal M e+O(\varepsilon^2)$，因为第 3 节已给出 $a,e$ 的偏导，而 $d,w$ 的一阶项由两种相消均为零。由 (12)、(13)，

$$
 F(0)=\Delta-\int_0^\delta(M_2'(s)-1)\,ds
      =-\mathcal A\varepsilon-\mathcal M e+O(\varepsilon^{3/2}).
$$

因此 $e=\pm D\varepsilon$ 时的值分居目标值两侧。还可验证解的唯一性。由 (7)，$|\partial_e M_2'(s)|\lesssim s^{-1/2}$，而 (9) 的光滑因子分解给出 $\partial_e\delta=O(\varepsilon)$。故上式积分对 $e$ 的导数为 $O(\sqrt\varepsilon)$，其中变上限项用 (12) 估计。于是 $\partial_e F(0)=-\mathcal M+o(1)$。式 (21) 唯一规定了区间内的 $e=e(\varepsilon)$，给出一族趋于原场的实二次场。

对 $p=1,3$，置 $t=\varepsilon^p$。由 (7)、(10) 和 $B=O(\varepsilon)$，在 $0<s\le t$ 上有

$$
 M_1'(s)=s^{q_1}(1+O(\varepsilon)),\qquad
 M_2'(\delta+s)=\delta^{q_2}(1+O(\varepsilon)).
$$

第二式用了 $t/\delta$ 有界。第一式保留了直到 $s=0$ 的幂因子，积分后得到

$$
 \begin{aligned}
 \frac{F(t)-F(0)}t
 &=\frac{t^{q_1}}{1+q_1}(1+O(\varepsilon))
       -\delta^{q_2}(1+O(\varepsilon))\\
 &=(p-2)\varepsilon\log\varepsilon+O(\varepsilon).
 \end{aligned}
 \tag{22}
$$

最后一步由 (20) 和 $\varepsilon^2\log^2\varepsilon=o(\varepsilon)$ 得到。结合 (21) 可知，对每个充分小的 $\varepsilon>0$，

$$
 F(0)>0,\qquad F(\varepsilon^3)<0,\qquad F(\varepsilon)>0 .
$$

这给出两个不同正根。由第 5 节，取较大的根为 $t_*$，两根之间已有一个 $F'$ 的零点，所以两根处 $F'$ 均非零。回归映射的导数是两路导数的比或其倒数，故两条周期轨道均双曲，因而孤立。

每个根对应的两个入口距离都趋于零。正则流管中的轨道段由连续依赖收敛到相应的分界线段。在 (8) 的鞍点方块内，入口横坐标为 $s_0\to0$，沿轨道 $X=e^v s_0$，$Y\le e^{-mv}$。因此 $X\ge h_0>0$ 时 $Y\le(s_0/h_0)^m$，而 $Y\ge h_0$ 时 $X\le s_0 h_0^{-1/m}$。因 $X,Y$ 各自单调地扫过趋于整个 $[0,1]$ 的区间，轨道段按 Hausdorff 距离趋于两条完整半轴段的并，包括鞍点。拼接各段并还原坐标得到对整个 $\Gamma$ 的 Hausdorff 收敛。在充分小的环形邻域中，每条闭轨只穿过横截该邻域的短截面 $\Sigma$ 一次，故绕数的绝对值为一。两条闭轨围住同一个内点，且由解的唯一性彼此不交，故二者同巢。这证明了下界。$\square$
