# Una reducción finita y una condición necesaria para nueve primos

## Alcance

Una cobertura es una familia finita de clases que cubre todos los enteros con módulos impares, distintos dos a dos y mayores que uno. Sea $Q$ su mínimo común múltiplo. La afirmación $\omega(Q)\ge10$ sigue pendiente en Lean. Aquí se demuestran una restricción para toda posible excepción y una reducción suficiente a un único problema finito. Los dos resultados se aplican a exponentes arbitrarios.

La tabla $d$ recoge los exponentes respecto de los primos de $Q$ en orden creciente. Si hay menos de nueve, se completa con ceros por la derecha. El paso a las bases $p=(3,5,7,11,13,17,19,23,29)$ se hace por la compresión de palabras de `Bridge11.lean`. Esta operación preserva los vectores de exponentes. Los nuevos residuos $t$ pueden cambiar. Las afirmaciones sobre posiciones se refieren a la tabla comprimida.

## 1. El punto de precio bajo

Para un punto $z=(u,v)$ del plano inicial, una etiqueta $i$ está activa si se cumplen simultáneamente las dos congruencias de bases 3 y 5 de dicha etiqueta. Llamamos libre al punto cuando ninguna etiqueta activa tiene sus siete últimos exponentes nulos. El cofactor se identifica por esos siete exponentes. Dos etiquetas con el mismo cofactor pueden tener exponentes diferentes en las primeras dos bases.

Sea $P_{k,x,y}(z)$ el precio local `explicit7` con los indicadores de etiquetas activas como pesos. Si $z$ es libre y este precio es menor que uno para $k\in\{1,2,3\}$ y $x,y\le4$, `cheap_excludes` descarta que las palabras estén cubiertas. La existencia del punto se llama `Cheap d t`. El precio es una cota analítica y puede no ser exacto.

El resultado `OddCoverCheckpoint.exact_layouts` demuestra

$$
\texttt{CoversLayouts rows}\quad\Longleftrightarrow\quad
\forall d,t,\quad d\text{ inyectiva sin vector cero}\ \Longrightarrow\ \texttt{Cheap d t}.
$$

La dirección hacia la derecha usa la estricta comparación de las cifras y el balance sobre la región preparada. Para el regreso se usa la libertad que concede la definición original de `Realization`. Una medida de masa uno en cada punto libre puede usar un parámetro de normalización distinto en el punto barato. Si su precio es $c<1$, al elegir $r=1-(1-c)/(1+|T|)$ se obtiene $(c-r)/(1-r)=-|T|$, suficiente para pagar la suma $T$ de los demás puntos. La reserva es positiva. Se puede tomar cualquier fila de una lista no vacía y una escala común suficientemente pequeña y estrictamente positiva. Es una equivalencia lógica. Todavía se necesita encontrar el punto barato. La validez de las cifras por sí sola no garantiza ese punto.

## 2. Cuánto se paga por tres etiquetas por cofactor

Supongamos que en un punto libre coinciden a lo sumo tres etiquetas por vector de los siete últimos exponentes. Usamos $k=3$, $x=y=0$. El coste inicial en 7 es cero. Si el estado de los niveles aceptados es $m$, el número ponderado de etiquetas por vector restante es a lo sumo $3m$. En el nivel $j$ el estado se multiplica por $j+1$. En una etapa de base $p$ y umbral $K$ la masa ponderada de las etiquetas que terminan allí es a lo sumo $3m/(p-1)$. Escribimos $D=p-1-K$ y $s=\min(K,6)$. Una cota de su contribución es

$$
\frac{(3m-K)_+}{D}\le
\frac{3m-s+(s-3)\mathbf 1_{m=1}}{D}.
$$

La cota se sigue por separado para $m=1$ y para $m\ge2$. Los umbrales sucesivos desde 11 son $4,4,6,8,12,16$. El perfil de constantes, incluyendo 3 y 5, es

$$
c=(1,1,2,5/3,3/2,8/5,9/5,11/5,7/3).
$$

Las leyes de los niveles cumplen $\mathbb E(j+1)\le1+c_p/(p-1)$ y $\Pr(j=0)=1-c_p/p$. Por ello basta propagar funciones $A m+B+C\mathbf 1_{m=1}$. La evaluación racional en $m=1$ de la cota total da

$$
M=\frac{12974942609}{15519504000},\qquad
\delta=1-M=\frac{2544561391}{15519504000}.
$$

Así, la ausencia de un punto barato obliga a que **en cada punto libre haya un cofactor con al menos cuatro etiquetas activas**. El cofactor puede depender del punto. Véanse `Triple13.lean`, `ThreeBound13.lean` y `PressureBound13.lean`.

## 3. El coste de descartar exponentes arbitrarios

Sea $H$ un vector de nueve cotas. Retenemos las etiquetas con $d_{ij}\le H_j$ para todo $j$. Ponemos $b_j(0)=1$ y $b_j(e)=c_j/p_j^e$ para $e>0$. El peso de una etiqueta es $W_i=\prod_{j=2}^8 b_j(d_{ij})$, con índices comenzando en cero.

En un punto libre de la tabla completa, el aumento del precio al reincorporar las etiquetas descartadas es a lo sumo la suma de sus pesos $W_i$ activos. La desigualdad se prueba en `Transfer13.lean` conservando el tope original al calcular las probabilidades y comparando los pesos de cola después. `Invariance13.lean` justifica eliminar las etiquetas de peso cero aunque cambie la altura de una coordenada. Si la tabla recortada tiene libre un punto que deja de ser libre al reincorporar etiquetas, una de las descartadas es pura y activa, de peso uno.

Al promediar sobre un plano que domina todas las profundidades, cada etiqueta tiene fracción de actividad a lo sumo $1/(3^{d_{i0}}5^{d_{i1}})$. Por inyectividad, la suma de los productos de nueve factores fuera de la caja se acota por series geométricas. El resultado formal de `Truncate13.lean` y `Finite13.lean` es

$$
T(H)=\sum_j \frac{c_j}{(p_j-1)p_j^{H_j}}
\prod_{l\ne j}\left(1+\frac{c_l}{p_l-1}\right).
$$

Una etiqueta que supera dos cotas puede contribuir dos veces a este mayorante. La proyección al rectángulo más pequeño tiene fibras de igual tamaño, como demuestra `fold_sum`. Si no hay punto barato para la tabla completa, la fracción de puntos libres de la tabla recortada con a lo sumo tres coincidencias por cofactor es a lo sumo $T(H)/\delta$. Es `sparse_bound`.

## 4. Una consecuencia para los módulos originales

En un rectángulo de lados $X=3^A$ e $Y=5^B$, al eliminar las potencias puras de 3 y las de 5 quedan al menos $(X+1)(3Y+1)/8$ puntos. Las potencias mixtas con ambos exponentes positivos eliminan como máximo $(X-1)(Y-1)/8$. El lema `OddCoverShape.quarter` obtiene al menos $(XY+X+2Y)/4$ puntos libres para toda tabla admisible. El cálculo usa la inyectividad una sola vez, para colocar simultáneamente las marcas.

El recorte $H=(6,4,3,2,2,2,2,2,2)$ da $X=729$, $Y=625$ y $T(H)<19749/10^6$. Los números certificados son

| Magnitud | Cota |
|---|---:|
| Puntos del plano | 455 625 |
| Puntos libres de la tabla recortada | al menos 114 401 |
| Puntos libres con a lo sumo tres coincidencias por cofactor | a lo sumo 54 880 |
| Puntos libres con cuatro coincidencias de algún cofactor | **al menos 59 521** |

El teorema `OddCoverMargin.forced_short` obtiene esta conclusión de cualquier cobertura con a lo sumo nueve primos. El teorema `forced_moduli` extrae cuatro módulos originales con el mismo vector **no nulo** de los últimos siete exponentes y con los nueve exponentes dentro de la caja indicada. No se impuso esa caja a los demás módulos. En particular, para una familia sin tal cuádrupla, `rank_ten_without_four` prueba la cota diez.

### Por qué las coincidencias no bastan

[Example13.lean](../Lean/Example13.lean) construye una tabla inyectiva de sesenta vectores no nulos dentro de la caja corta. Para cada una de las quince parejas de residuos módulo 3 y módulo 5 se elige un vector de los últimos siete exponentes distinto y con exponente positivo en 7. Para ese vector se usan las cuatro parejas de exponentes iniciales $(0,0),(1,0),(0,1),(1,1)$ y se fijan como objetivos los residuos de la pareja elegida. Los objetivos en los siete ejes restantes son cero.

Todo punto es libre y tiene cuatro coincidencias por el cofactor asociado a su pareja de residuos. Sin embargo, una palabra de coordenada 7 igual a uno queda fuera de todas las cajas. El lema `OddCoverExample.example_layout` muestra que la condición necesaria de coincidencias puede cumplirse incluso en todo el plano sin haber cobertura. No es un contraejemplo a `Goal13` ni al problema de coberturas.

## 5. El problema finito que queda

Para cada punto libre de la tabla recortada se define

$$
G(z)=\max_{k\in\{1,2,3\},\ x,y\in\{0,1,2,3,4\}}
\min\{1,(1-P_{k,x,y}(z))_+\}.
$$

Se toma $G(z)=0$ en los demás puntos. Las 75 elecciones forman un subconjunto de las elecciones permitidas para `Cheap`. Si el promedio de $G$ es mayor que $T(H)$, `lift_test` produce un punto barato para la tabla completa. La monotonía de `Monotone13.lean` demuestra que añadir etiquetas no puede aumentar $G$. Toda tabla recortada se completa hasta tener una etiqueta por cada vector no nulo de la caja, extendiendo los residuos arbitrariamente para los vectores ausentes.

Para $H=(29,20,16,13,12,11,11,10,10)$ el kernel verifica $T(H)<2\cdot10^{-13}$. En `Full13.lean`, `Goal13` pide que el promedio de $G$ sea estrictamente mayor que $2\cdot10^{-13}$ para **cada** asignación de residuos de las dos primeras coordenadas de esa tabla maximal. Por tanto

$$
\texttt{Goal13}\Longrightarrow\texttt{CoversLayouts rows}
\Longrightarrow \omega(Q)\ge10 \quad\text{para toda cobertura}.
$$

La primera hipótesis sigue abierta. Es suficiente y no se ha probado necesaria. Con 33 963 209 279 vectores no nulos y $3^{29}5^{20}$ puntos, enumerar las asignaciones literalmente sería inviable. Los 282 660 pares de enteros de las tablas anteriores corresponden a otra reducción. No certifican este promedio. El resultado sobre el recorte se puede usar también con cotas distintas o para subfamilias.
