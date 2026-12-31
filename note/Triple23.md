# Tres cofactores simultáneos en el plano de bases 3 y 5

**Proposición.** En una cobertura impar finita de módulos distintos mayores que uno con a lo sumo nueve primos en el mínimo común múltiplo, una fracción estrictamente mayor que $3/200$ del **plano comprimido entero** corresponde a puntos libres en los que existen **tres cofactores distintos con al menos cuatro clases activas cada uno**. Los tres cofactores pueden variar de un punto a otro. Los exponentes son arbitrarios. La sección 5 da además límites explícitos para los exponentes de los doce testigos.

Así, se necesitan al menos doce módulos distintos distribuidos en tres grupos de cuatro. En cada grupo coinciden los últimos siete exponentes y estos vectores son distintos entre grupos. Esta conclusión complementa la [condición de dos cofactores](Double22.md), que se aplica en una fracción mayor del plano.

La prueba escrita usa el [verificador de fracciones exactas](../exact/triple23.py). La [aritmética finita en Lean](TripleKernel23.md) comprueba los precios, perfiles y extremos. El argumento que relaciona estas cuentas con la cobertura es escrito y no resuelve las premisas de la cota de diez primos.

## 1. El plano y los costes de concentración

Usamos la compresión por dígitos de la [sección 1 de la nota anterior](Double22.md). Los módulos son de la forma $3^a5^b d$, con $d$ soportado en $P=(7,11,13,17,19,23,29)$. Para un punto $z$ de las dos primeras coordenadas, $m_d(z)$ cuenta las clases activas con ese cofactor, con independencia de que cubran algo en las coordenadas restantes. Un punto es libre si $m_1(z)=0$. Llamamos excepción a cada $d>1$ con $m_d(z)>3$. Todas las probabilidades del plano se calculan respecto a la medida uniforme total.

Sean $X,Y$ las fracciones que sobreviven en las dos coordenadas tras retirar las clases de módulos potencias puras de 3 y de 5, respectivamente. Se tiene $X>1/2,\ Y>3/4$. Los mixtos con $d=1$ ocupan menos de $1/8$ por las series geométricas. Por tanto, el conjunto libre $F$ satisface $\Pr(F)>XY-1/8$.

Para $h\ge 2$ ponemos

$$
H(h)=15/8-h+\sum_{a,b\ge1,\ ab<h}(h-ab)\frac8{3^a5^b}.
$$

Usaremos una mejora de la cota de concentración de la sección 3 de [Double22](Double22.md).

$$
\mathbb E[{\bf1}_F(m_d-h)_+]\le
J_h(X,Y)=H(h)-\frac{1-X}{4\cdot5^{h-1}}-\frac{1-Y}{2\cdot3^{h-1}}.
\tag{1}
$$

En efecto, podemos ampliar $F$ al producto de los dos conjuntos supervivientes. En cada coordenada reordenamos los cilindros a segmentos iniciales anidados y el conjunto superviviente a un segmento inicial de su medida. Esto solo aumenta la integral. Para verlo, fijamos la otra coordenada. La integral de la parte positiva sobre el conjunto superviviente es el máximo de $\int_T(m_d-h)$ sobre sus subconjuntos. Si $T$ tiene medida $t$, cada cilindro contribuye como máximo el mínimo de $t$ y su medida, y el segmento inicial de longitud $t$ alcanza simultáneamente estos límites tras el reordenamiento. Se repite la operación en la otra coordenada. Podemos añadir los pares de exponentes ausentes pues hay a lo sumo una clase por par y cofactor.

En el cuadrado unidad el número total reordenado es $(U+1)(V+1)$ con $\{U\ge a\}=[0,3^{-a})$ y $\{V\ge b\}=[0,5^{-b})$ en sus respectivas coordenadas. La integral de su exceso sobre $h$ es $H(h)$, por la identidad $x_+=x+(-x)_+$. En la franja horizontal descartada se tiene $V=0$, por lo que la pérdida es $(1-Y)\sum_{a\ge h}3^{-a}$. La franja vertical da el otro término y su intersección aporta cero. Esto prueba (1).

## 2. Un criterio local de distorsión

Fijamos un punto libre. Las clases activas en las siete coordenadas restantes deben cubrir ese producto. Para cada $p$ en orden creciente elegimos un factor constante $1\le c_p\le 5$. Llamamos terminales en $p$ a las clases cuyo cofactor tiene mayor primo $p$. Dadas las coordenadas anteriores, sea $L_p$ la suma de $p^{-v_p(d)}$ sobre las terminales en $p$ cuyos prefijos anteriores se satisfacen. La fracción prohibida en la coordenada $p$ es a lo sumo $L_p$.

En cada paso elegimos una distribución con densidad a lo sumo $c_p$ respecto a la uniforme que concentra tanta masa como sea posible fuera del conjunto prohibido. Si la fracción prohibida es $b$, esto deja probabilidad de fallo $\max(0,1-c_p(1-b))$, a lo sumo $(1-c_p+c_pL_p)_+$. La construcción continúa incluso después de un fallo. Para que haya cobertura es necesario, por la cota de la unión, que

$$
1\le\sum_p\mathbb E[(1-c_p+c_pL_p)_+].
\tag{2}
$$

Para acotar cada esperanza desde arriba reemplazamos las coordenadas previas por niveles independientes $J_q$ con $\Pr(J_q\ge a)=c_q/q^a$ para $a\ge1$. Una condición de profundidad $a$ queda activa cuando $J_q\ge a$ y la profundidad cero siempre se cumple. La sustitución se hace en orden inverso, condicionando en las coordenadas anteriores y fijando los niveles independientes ya introducidos. Cada indicador real tiene probabilidad condicional a lo sumo la del indicador que lo reemplaza. Para pesos no negativos la esperanza de la parte positiva de una suma ponderada menos una constante está acotada por la de los indicadores anidados con esas probabilidades superiores. Se prueba maximizando la integral sobre un conjunto de medida $t$ igual que en (1). No se usa independencia de las clases reales.

### 2.1. Tres clases de referencia y excepciones de potencia pura

Escribimos $i=\max(2,m_7)$ y, por ahora, suponemos $i\le4$. Usamos hasta tres clases por cofactor, salvo que para $d=7$ usamos $i$. Las clases inexistentes se añaden solo como sumandos positivos al mayorante. Un exceso $e=m_d-3$ en una potencia pura especial $d=p^a$ de la lista de la sección 3 se incorpora como $e/d$ a $x_p$. Inicialmente $x_7=(i-3)/7$ y $x_p=0$ para $p>7$.

Con $M_p=\prod_{q<p,\ q\in P}(J_q+1)$, tras las sustituciones la suma terminal de referencia, incluidas esas potencias especiales, está acotada por

$$
3M_p/(p-1)+x_p.
$$

Esto usa la serie completa de exponentes positivos de $p$ y todas las elecciones de exponentes previos entre cero y $J_q$. La corrección negativa para $i=2$ es lícita porque en el primer paso las tres copias de $7$ de la serie se reemplazan por dos.

Para cada una de las ocho filas $k$ declaradas en **K** del verificador, tomamos

$$
c_p=\frac1{\max(1/5,\,1-x_p-3k_p/(p-1))}.
$$

Los factores están entre 1 y 5. La contribución de referencia de (2) queda acotada por

$$
1+c_p\left(\frac{3\mathbb E M_p}{p-1}+x_p-1\right)
+\sum_{j=1}^6\Pr(M_p=j)\left[c_p\left(1-x_p-\frac{3j}{p-1}\right)-1\right]_+.
\tag{3}
$$

La corrección es nula para $j\ge k_p$, con $k_p\le 6$. No se trunca la media. Al avanzar, se multiplica por $1+c_p/(p-1)$. Las seis probabilidades se actualizan por convolución multiplicativa usando $\Pr(J_p+1=1)=1-c_p/p$ y $\Pr(J_p+1=l)=c_p(p-1)/p^l$ para $l\ge2$. Los valores mayores no regresan a la tabla. Lo calcula **profile**.

### 2.2. Otras excepciones

Cada exceso de $e$ clases de un cofactor $d$ no incorporado a $x_p$ añade a la cota a lo sumo

$$
\frac e d\prod_{p\mid d} c_p
\tag{4}
$$

por la desigualdad $(a+b)_+\le a_++b$ para $b\ge0$ y las probabilidades de activación de los niveles previos.

En lo que sigue solo necesitamos estudiar puntos con **a lo sumo dos excepciones**. Las excepciones especiales de soporte mixto se cobran directamente por (4). Si hay una excepción fuera de la lista especial, queda a lo sumo otra que pueda hacer crecer alguno de los $x_p$ por encima de cero, incluido $d=7$. En consecuencia, poniendo

$$
b_p=\max_{k\in K}\frac{p-1}{p-1-3k_p},
\qquad
C(S)=\left(\prod_{p\in S} b_p\right)\max_{p\in S}\frac5{b_p},
$$

se cumple $\prod_{p\in S}c_p\le C(S)$ para el soporte $S$ de tal excepción. Todos los $b_p$ están entre 1 y 5. La excepción se representa por un elemento de tipo $0$ con intensidad $u=\lceil50C(S)e/d\rceil$, que paga $u/50$ en lugar de (4). Si hay dos de estas excepciones, se conservan los dos elementos por separado.

## 3. Certificado finito para los puntos con a lo sumo dos excepciones

El diccionario **PRICE** del verificador contiene los 27 cofactores especiales y el tipo $0$. Cada terna $(a,n,b)$ del tipo $r$ aporta $(n/b)(u-a)_+$ al precio $f_r(u)$. Para los especiales $u=(m_r-3)_+$. Para el tipo $0$ se usa la intensidad anterior. En particular $f_0(u)=(u-9)_+/8$.

Sumamos un coste no negativo en cada punto del plano mediante la expresión

$$
T=\frac{(m_7-2)_+}3+\sum_{r\ \mathrm{especial}}f_r((m_r-3)_+)
+\sum_{d\ \mathrm{exterior}} f_0\left(\left\lceil\frac{50 C(\operatorname{supp}d)(m_d-3)_+}{d}\right\rceil\right),
\tag{5}
$$

donde los exteriores son todos los cofactores mayores que uno salvo el 7 y los 27 especiales. El precio se define incluso si hay más de dos excepciones.

Afirmamos que **todo punto libre cubierto con a lo sumo dos excepciones tiene $T\ge1$**. Si $m_7\ge5$ basta el primer término. En otro caso $i\in\{2,3,4\}$ y si $T<1$ los demás precios suman menos de $(5-i)/3$. Solo puede haber dos elementos adicionales cuando $i\le3$ y uno cuando $i=4$. Los tipos son distintos, salvo la posible pareja $(0,0)$.

La función **local** enumera para cada lista de uno o dos tipos todos los vectores enteros positivos maximales con precio estrictamente inferior a ese límite. Basta mirar hasta intensidad 100 porque el precio de cada tipo ya es al menos uno allí. Para dos tipos se recorre la primera intensidad en orden creciente, manteniendo la mayor segunda intensidad admisible, que es no creciente. Solo se comprueba un par cuando aumentar la primera intensidad rompe la desigualdad. La lista vacía está dominada por cualquier caso de un elemento de intensidad uno.

Para cada vector maximal, **exclude** comprueba que existe una fila $k$ para la que la suma de (3), (4) y los términos de tipo $0$ es estrictamente inferior a $1249/1250$. Se usan los mismos factores fijos calculados en ese extremo para todo vector menor. Los términos de (2) son crecientes en las multiplicidades para factores fijos. La cota $C(S)$ usada en el extremo sigue siendo válida cuando hay tipo $0$ pues el número de las demás excepciones se mantiene a lo sumo en uno. Los 5 190 extremos quedan excluidos. El mayor de los costes elegidos es

$$
\frac{392083990858447218256789129463233922}{392402901585136580294420284940044125}<\frac{1249}{1250}.
$$

Esto contradice (2) en todos los casos de precio insuficiente.

## 4. Suma de los precios sin cota de altura

La esperanza de $\mathbf1_F T$ se acota sumando (1) con los coeficientes de (5). Para los cofactores especiales cada término $(n/b)(u-a)_+$ cuesta a lo sumo $(n/b)J_{3+a}(X,Y)$. El 7 cuesta a lo sumo $J_2(X,Y)/3$.

Para tratar los exteriores, a cada soporte no vacío $S$ le asociamos $r=\prod_{p\in S}p$, salvo para $\{7\}$ donde tomamos $r=49$ porque el 7 ya está pagado. Todos los cofactores correspondientes son $rg$ con $g$ soportado en $S$. Sea $t=50C(S)/r$. Para $e=(m_{rg}-3)_+$,

$$
f_0(\lceil te/g\rceil)
\le \frac{t}{8g}\left(e-\frac{8g}{t}\right)_+
\le \frac{t}{8g}\left(m_{rg}-3-\min(60,\lfloor 8g/t\rfloor)\right)_+.
$$

Cuando $g=1$ solo se usa esta cota si $r$ no es especial. Cuando $g>1$ basta sustituir $g$ dentro del suelo por $\min S$ y sumar $\sum_{g>1}1/g=\prod_{p\in S}p/(p-1)-1$ sobre ese soporte permitido. El número 60 limita la longitud de una suma en $H$, nunca los exponentes de los módulos.

La función **global_bound** calcula el resultado afín

$$
\mathbb E[{\bf1}_F T]\le C_0+A(X-1/2)+B(Y-3/4),
$$

con $C_0\le 234937538/10^9<47/200$, $A\le 17268819/10^9<3/4$ y $B\le62957658/10^9<1/2$. Por la sección 3, la fracción de puntos libres con tres o más excepciones supera

$$
XY-1/8-C_0-A(X-1/2)-B(Y-3/4)
\ \ge\ 1/4-C_0\ >\ 3/200.
$$

La primera desigualdad no estricta se obtiene expandiendo el producto alrededor de $(1/2,3/4)$. Esto demuestra la proposición.

## 5. Alturas finitas para los doce testigos

La simultaneidad puede exigirse dentro de una lista finita de vectores de exponentes. Se ordenan las coordenadas por las nueve bases comprimidas $3,5,7,11,13,17,19,23,29$. Cada fila da cotas inclusivas, aplicadas a **cada uno de los doce módulos** en el punto considerado.

| Cotas de los nueve exponentes | Fracción del plano con esos testigos |
| --- | ---: |
| $(20,13,10,8,7,7,6,6,6)$ | $>3/200$ |
| $(16,11,8,6,6,5,5,4,4)$ | $>1/100$ |
| $(16,10,7,6,5,5,4,4,4)$ | $>1/1000$ |

Los módulos y el punto pueden cambiar entre filas. Los primos de la familia original se ordenan por tamaño. Como la compresión conserva los exponentes, las cotas se aplican por posición en ese orden. La cobertura completa puede contener módulos de alturas arbitrarias.

**Demostración.** Fijemos la caja $(A,B,(k_p)_{p\in P})$. Llamemos interior a un cofactor con todos sus exponentes a lo sumo $k_p$. En cada punto mantenemos el conjunto libre $F$ de la familia completa. Para los cofactores interiores $d>1$ contamos en $m'_d$ solo las clases activas con $a\le A$ y $b\le B$. Para los restantes $d>1$ ponemos $m'_d=0$. Usamos el precio $T'$ de (5) con estos nuevos conteos. Por monotonía, $0\le T'\le T$.

Supongamos que el punto libre no tiene tres cofactores con $m'_d\ge4$ y que $T'<1$. Elegimos los factores de distorsión de la sección 3 para estas multiplicidades. Con dichos factores fijos, las cotas de referencia y los excesos retenidos cuestan menos de $1249/1250$. Al reintroducir las clases omitidas se aplica (4), ahora usando la cota universal $c_p\le5$. Para los cofactores fuera de la caja ya se han pagado tres copias de referencia, incluso si $m'_d=0$. El cofactor 7 es interior en las tres filas. La corrección negativa de la sección 2.1 para el 7, si corresponde, se calcula con $m'_7$ y se pagan todas las clases omitidas del 7. Así, el término adicional está acotado por

$$
R=\sum_{\substack{d>1\\ d\ \mathrm{interior}}}
 \frac{5^{\omega(d)}}{d}(m_d-m'_d)
+\sum_{d\ \mathrm{fuera}}\frac{5^{\omega(d)}}{d}(m_d-3)_+ .
$$

Esta comparación se hace sobre las cargas y los niveles anidados de la familia completa. No se supone que las clases retenidas cubran el producto. Por (2) necesariamente $R>1/1250$. En consecuencia, en todo punto libre que carece de los tres grupos buscados se cumple $1\le T'+1250R$.

Sea $D=\prod_{p\in P}(1+5/(p-1))=38709/4096$. Al sumar la primera parte de $R$ sobre el plano completo, cada par de exponentes omitido cuesta como máximo $3^{-a}5^{-b}$ antes del factor de cofactor, por la distinción de módulos. La suma geométrica en $a>A$ o $b>B$ queda acotada por $(15/8)(3^{-A}+5^{-B})$. En la segunda parte aplicamos (1) con $h=3$, usando $J_3\le H(3)=407/1800$. La suma de $5^{\omega(d)}/d$ sobre los cofactores con exponente en $p$ mayor que $k_p$ es $D\,5/((p+4)p^{k_p})$, sustituyendo el factor de $p$ por su cola geométrica. La unión sobre $p$ da

$$
\mathbb E[{\bf1}_F R]\le
E=\frac{15}{8}(D-1)(3^{-A}+5^{-B})
 + \frac{407}{1800}D\sum_{p\in P}\frac{5}{(p+4)p^{k_p}}.
$$

Por la sección 4 y $C_0<234938/10^6$, la proporción de puntos con los testigos de la caja es estrictamente mayor que $15062/10^6-1250E$. La evaluación racional de esta última expresión da cotas inferiores de $15001209/10^9$, $10298134/10^9$ y $1237740/10^9$, respectivamente. Esto prueba las tres filas. La verificación de [TripleHeight23](../Lean/TripleHeight23.lean) redondea cada término de $E$ hacia arriba en unidades de $10^{-15}$ y comprueba directamente los objetivos de la tabla.

## Reproducción y alcance

Desde la raíz del repositorio, ejecutar con Python 3.10 o posterior las dos verificaciones

~~~sh
python3 exact/triple23.py
python3 exact/cross_triple23.py
~~~

No se necesita instalar dependencias. El código usa fracciones exactas y comprueba desigualdades estrictas. La selección de los precios y perfiles es una propuesta finita cuya validez comprueba el programa. La demostración de que esas comprobaciones bastan es el argumento matemático anterior. Es una aplicación del método de distorsión utilizado en [la nota 13](Margen13.md) junto con el reordenamiento de cilindros. La afirmación de simultaneidad no basta por sí misma para excluir una cobertura.
