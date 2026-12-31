# Dos cofactores con cuatro incidencias simultáneas

**Resultado parcial, 30 de diciembre de 2026.** Supongamos que una familia finita de clases de congruencia de módulos impares mayores que uno, distintos dos a dos, cubre los enteros y que el mínimo común múltiplo tiene a lo sumo nueve primos distintos. En el plano comprimido de bases 3 y 5, una fracción estrictamente mayor que

$$
\frac{33\,536\,181}{10^9}>\frac1{30}
$$

del **plano entero** consiste en puntos libres en los que hay **dos cofactores distintos con al menos cuatro clases activas cada uno**. La pareja puede variar con el punto. No se impone cota a los exponentes.

En particular se necesitan ocho módulos distintos en dos grupos de cuatro, con los mismos siete exponentes finales dentro de cada grupo y vectores finales diferentes entre grupos. La [revisión 13](Margen13.md) imponía una coincidencia cuádruple en cada punto libre y daba además información sobre alturas pequeñas. Aquí se refuerza la simultaneidad en una parte del plano sin asegurar esas alturas pequeñas para los ocho módulos.

La demostración siguiente es escrita y tiene un certificado aritmético en [Lean](../Lean/Double22.lean). Los argumentos de probabilidad, compresión y paso a alturas arbitrarias de esta nota no están formalizados conjuntamente. Este resultado no descarga ninguna premisa de [rank_ten21](../Lean/Closure21.lean).

## 1. El plano inicial

Ordenamos las bases primas del período. En la coordenada de índice $i$, restringimos los dígitos desde el menos significativo a los valores permitidos por el $i$-ésimo primo impar. Un prefijo incompatible desaparece y uno compatible conserva su longitud. Esta restricción de un producto cubierto sigue cubierta, y los vectores de exponentes siguen siendo distintos. Añadimos coordenadas de profundidad cero si faltan primos. Es la compresión utilizada en [Bridge11](../Lean/Bridge11.lean).

Escribimos los módulos comprimidos como $3^a5^b d$, donde $d$ tiene todos sus primos en $P=\{7,11,13,17,19,23,29\}$. Elegimos uniformemente los dígitos de las dos primeras coordenadas. En un punto $z$ llamamos activas a las clases cuyos dos primeros prefijos se cumplen. Sea $m_d(z)$ su número para el cofactor $d$. Un punto es libre si $m_1(z)=0$. En tal punto los prefijos de las clases activas en las coordenadas restantes deben cubrir el producto de esas siete coordenadas.

Las potencias puras de 3 y de 5 eliminan en sus coordenadas fracciones estrictamente menores que $1/2$ y $1/4$. Por independencia queda más de $3/8$. Los módulos mixtos con $d=1$ eliminan a lo sumo $\sum_{a,b\ge1}3^{-a}5^{-b}=1/8$. Luego la fracción libre es mayor que $1/4$.

## 2. Una desigualdad de evitación

Usamos el principio de Shearer por soportes. Para cada subconjunto no vacío $S\subseteq P$ hay un evento $E_S$ que depende solo de las coordenadas de $S$, de probabilidad a lo sumo $w_S$. Para $A\subseteq P$ sea $Z_w(A)$ la suma de $\prod_{S\in I}(-w_S)$ sobre las familias $I$ de subconjuntos no vacíos de $A$ disjuntos dos a dos, incluida la familia vacía. Para $p\in A$ vale

$$
Z_w(A)=Z_w(A\setminus\{p\})-
\sum_{p\in S\subseteq A} w_S Z_w(A\setminus S).
$$

Si todos estos valores son positivos se pueden evitar todos los eventos. En efecto, sea $f(A)$ la probabilidad de evitar los eventos de soporte contenido en $A$. La cota de la unión y la independencia entre $E_S$ y los eventos sobre $A\setminus S$ dan

$$
f(A)\ge f(A\setminus\{p\})-\sum_{p\in S\subseteq A} w_S f(A\setminus S).
$$

Por inducción sobre $|A|$ se tiene $f(A)>0$ y
$f(A)/f(A\setminus\{p\})\ge Z_w(A)/Z_w(A\setminus\{p\})$.
En efecto, empezamos en $f(\varnothing)=1$. Para el paso, multiplicar las razones ya probadas en una cadena desde $A\setminus S$ hasta $A\setminus\{p\}$ acota cada $f(A\setminus S)/f(A\setminus\{p\})$ por la razón correspondiente de $Z_w$. Basta dividir la última desigualdad por $f(A\setminus\{p\})$.

En una fibra libre tomamos como $E_S$ la unión de las clases activas de soporte exterior exacto $S$. Si cada $d>1$ tiene a lo sumo tres clases activas, son admisibles los pesos

$$
w_S=3\prod_{p\in S}(p-1)^{-1},
$$

por la suma geométrica de todos los exponentes positivos. Escribimos $Z=Z_w$. Con $D(A)=\prod_{p\in A}(p-1)$ y $B(A)=D(A)Z(A)$ se obtiene

$$
B(\varnothing)=1,\qquad B(A)=(p-1)B(A\setminus\{p\})-3\sum_{T\subseteq A\setminus\{p\}}B(T).
$$

Tomando $p=\max A$, **positive_table** comprueba la recurrencia y positividad de las 128 entradas. **ratio_table** verifica las $3^7=2187$ comparaciones que siguen, después de cancelar denominadores.

$$
Z(P)=\frac{1175579}{42577920},\qquad
Z(A)Z(P\setminus S)\ge Z(P)Z(A\setminus S)
\quad(S\subseteq A\subseteq P).
$$

Por tanto es imposible que todos los $m_d$ sean a lo sumo tres en una fibra libre cubierta. Supongamos que **solo un cofactor** $d>1$ excede tres, de soporte $S$. Aumentamos únicamente $w_S$ en $(m_d-3)/d$. Para todo $A$ que contiene $S$, el polinomio disminuye exactamente en $(m_d-3)Z(A\setminus S)/d$ por linealidad en ese peso. Para los demás $A$ no cambia. Por las comparaciones anteriores, si $m_d-3<R_d$ todos los polinomios seguirían siendo positivos, donde

$$
R_d=\frac{d Z(P)}{Z(P\setminus S)}
=\frac{d B(P)}{D(S)B(P\setminus S)}.
$$

Así, si solo hay una excepción, se necesita $m_d\ge 3+\lceil R_d\rceil$. Por ejemplo, para $d=7,11,13$ se necesitan respectivamente 5, 7 y 8 clases. Este umbral individual no se exige cuando hay varias excepciones.

## 3. Cuánto puede ocupar un único cofactor

Para cada $d$ fijo hay a lo sumo un rectángulo de actividad por par $(a,b)$, de medida $3^{-a}5^{-b}$. Para todo entero $h\ge0$,

$$
\mathbb E[(m_d-h)_+]\le H(h)=\mathbb E[((U+1)(V+1)-h)_+],
$$

donde $U,V$ son independientes y $\Pr(U\ge i)=3^{-i}$, $\Pr(V\ge j)=5^{-j}$ para enteros no negativos. La medida de esta comparación es la del plano entero.

Para demostrarlo, fijamos la segunda coordenada y tomamos los cilindros de la primera que intervienen. Si $m$ es su multiplicidad, la integral de $(m-h)_+$ es el máximo de $\int_T(m-h)$ sobre todos los conjuntos $T$. Para medida $t$ de $T$, la contribución de cada cilindro es a lo sumo el mínimo de $t$ y su medida. Al reemplazar los prefijos por ceros, los cilindros quedan anidados y un segmento inicial de longitud $t$ en orden de prefijos alcanza simultáneamente estos mínimos. La sustitución es la misma para cada valor de la segunda coordenada. Repetimos en la segunda coordenada fijando la primera. Finalmente añadimos todos los pares ausentes, extendiendo las dos sucesiones de dígitos con dígitos independientes. El número de prefijos de ceros, contando el vacío, es $1+U$ y $1+V$, respectivamente. Esto prueba la desigualdad. No se necesita reordenar simultáneamente cofactores distintos.

Como $\mathbb E[(U+1)(V+1)]=15/8$, la identidad $x_+=x+(-x)_+$ da la fórmula finita

$$
H(h)=\frac{15}8-h+
\sum_{(i+1)(j+1)<h}\frac{8\,[h-(i+1)(j+1)]}{15\cdot3^i5^j},
\quad i,j\ge0.
$$

Para $h<3+\lceil R_d\rceil$ la probabilidad de la excepción única de cofactor $d$ es a lo sumo

$$
\frac{H(h)}{3+\lceil R_d\rceil-h}.
$$

## 4. Los 17 términos y la cola

Para un soporte $S$, el menor cofactor es el producto de sus primos. Si tiene dos o más primos, cualquier otro cofactor es al menos ese producto por $\min S$. Para un único primo consideramos también su cuadrado y el resto empieza en su cubo. **cofactor_split** verifica que estos restos tienen $R_d\ge40$ y que quedan los siguientes 17 cofactores con $R_d<40$. La segunda fila da los cortes $h$.

| $d$ | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 49 | 77 | 91 | 119 | 121 | 133 | 143 | 161 | 187 | 203 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $h$ | 3 | 5 | 6 | 8 | 10 | 12 | 18 | 8 | 8 | 9 | 12 | 35 | 15 | 21 | 18 | 32 | 24 |

Para $R_d\ge40$ elegimos $h=35$. El denominador es al menos $R_d-32\ge R_d/5$. Podemos sobreestimar la suma de la cola extendiéndola a todos los cofactores mayores que uno con primos en $P$. La suma completa es

$$
5H(35)\sum_{d>1}\frac1{R_d}
=5H(35)\frac{\sum_{T\subsetneq P}B(T)}{B(P)}.
$$

La igualdad agrupa los exponentes por soporte y usa $\sum_{\operatorname{supp}(d)=S}1/d=1/D(S)$. No hay truncación de exponentes. **valid_cuts**, **rounded_values** y **bound** verifican los denominadores positivos, los redondeos hacia arriba en unidades de $10^{-9}$ y la comparación final. Se suma un redondeo por cada uno de los 17 términos y uno para la cola.

$$
\Pr(\text{libre con una sola excepción})\le
\frac{216204462+259357}{10^9}=\frac{216463819}{10^9}<\frac{13}{60}.
$$

Como la fracción libre supera $1/4$ y no puede haber cero excepciones, la fracción con al menos dos supera $33536181/10^9$. Esto prueba el resultado enunciado.

## 5. Relación con la positividad de dos copias

[Daniel Seijo, lema 4.3](https://github.com/palmentropyc/erdos-7/blob/main/PROOF.md) demuestra positividad para dos copias de los divisores exteriores con tantos primos exteriores como el primo mínimo. Al separar el 3, su caso tiene tres primos exteriores. La extensión literal a ocho primos exteriores falla. Para

$$
M=5^3 7^2\cdot11\cdot13\cdot17\cdot19\cdot23\cdot29
$$

el polinomio de las dos copias da $-908932647/188699385875<0$. En efecto, cada bloque de una partición de los primos usados admite dos elecciones de copia. Sus momentos firmados satisfacen $C_0=1$ y $C_{n+1}=-2\sum_{j=0}^n\binom nj C_j$ al separar el bloque del último elemento. Dan $(1,-2,2,2,-6,-14,26,178,90)$. Con $X_p=\sum_{j=1}^{v_p(M)}p^{-j}$, se suma $C_i$ por el coeficiente de grado $i$ en $\prod_{p\mid M}(1+X_p t)$. **negative_example** comprueba el numerador y el denominador con esos nueve coeficientes. El valor negativo refuta la hipótesis de positividad de esa extensión y no dice que la densidad sea negativa. Tampoco contradice el [resultado de Seijo](https://erdosproblemaday.com/submission/l73qoc).

Aquí se separan **dos** bases antes de usar **tres** copias y se mide el conjunto de fibras con una sola excepción. El principio de positividad por soportes tiene también antecedentes en [estas notas sobre nueve primos](https://github.com/MikeTheWiTness/odd-covering-systems). No se reivindica prioridad del método.

## Reproducción

Desde la raíz del repositorio, con Python 3.10 o posterior y Lean 4.28.0, ejecutar

~~~sh
python3 exact/double22.py
(cd Lean && lean -s 131072 -o Double22.olean Double22.lean)
(cd Lean && ulimit -s 262144 && LEAN_PATH=. leanchecker --verbose Double22)
~~~

El [verificador racional](../exact/double22.py) calcula la tabla por momentos de particiones, enumera enteros hasta el límite $40/Z(P)$ y evalúa $H$ condicionando en $U$. El [módulo de Lean](../Lean/Double22.lean) usa una recurrencia por subconjuntos, divide los cofactores por soporte y suma la corrección finita. La división entera del término no nulo de la corrección es exacta porque $i+1,j+1\le h$. El módulo es independiente de Mathlib. El [registro](../logs/double22.log) incluye la versión y las dependencias axiomáticas. La prueba numérica usa reducción en el kernel. El enlace de esos cálculos con los eventos y el enunciado inicial es la demostración escrita de esta nota.
