# Marca común y selección de capas

El cálculo de `common24.py` contrasta las 280 marcas de cada una de las 2.808 ternas de `Selection20` contra su presupuesto en `BankData21`. Las 786.240 comparaciones incluyen todas las marcas que examina el campo `Common`. Las dos implementaciones numéricas usan las tablas Lean como datos de entrada y se ejecutan fuera del kernel. El criterio de selección y su cota inferior tienen además una demostración general en Lean.

## Cálculo completo

Las entradas se toman directamente de `Selection20`, `BankData21`, `PriceData21`, `MatrixData20`, `Plan18` y `Restricted19`. Para el presupuesto se toma el mínimo de las propuestas sobre toda la órbita del vértice. En esta órbita se permiten filas de igual masa en la misma rama y permutaciones de columnas que fijen el cero y preserven todas las masas, con su acción inducida en el bloque. En particular se incluyen todos los vértices que se normalizan al elegido, por lo que este mínimo basta. Las 21.996 tarifas se comprueban a partir de los coeficientes de las dos familias de bisagras. Las máscaras de poda se usan para contar y comparar por separado las marcas retenidas.

Fijemos una terna, una de las ramas y una capa \(l=(u,v)\). Sean \(U=u+1\) y \(V=v+1\). Para cada marca \(x\) de esa rama se suma el coste inicial de todas las celdas activas y se añade el máximo del incremento con \(UV\) incidencias concentradas en una celda. Sea \(A_l(x)\) el resultado antes del redondeo, incluidos los numeradores de las masas. El denominador de la capa es \(d_l\). En el caso \(u=1\), la implementación completa cancela el factor común para pasar de \(4/18\) a \(2/9\). La segunda lo conserva.

Para cada subconjunto \(S\) de los tres ejes de fila, columna y bloque, sea \(A_{l,S}(x)\) el máximo al variar sólo los ejes de \(S\). Asignamos a \(S\) la multiplicidad \(m_l(S)\) dada por el producto de los factores \((u,v,v)\) de los ejes incluidos. Su suma vale \(UV^2\). Los dos cobros son

\[
 C_l(x)=\left\lceil\frac{\sum_S m_l(S)A_{l,S}(x)}{d_lUV^2}\right\rceil,
 \qquad F_l=\left\lceil\frac{\max_y A_l(y)}{d_l}\right\rceil.
\]

Todos los máximos se toman en la misma rama. Para la marca común, el mismo \(x\) se usa al sumar los 108 valores \(C_l(x)\). El máximo de esa suma coincide con el presupuesto en las 2.808 ternas. Entre las 200.262 marcas retenidas hay 2.853 igualdades. El margen positivo más pequeño es uno en el grupo 1257, perfil de índice 4, vértice 55, marca 243. El presupuesto vale 297.959.377 y el cobro 297.959.376.

## Selección mínima entre ambos cobros

Siempre se cumple \(C_l(x)\le F_l\), porque los máximos restringidos están acotados por el máximo completo y el redondeo es monótono. Sea \(B\) el presupuesto de la terna. Definamos \(s_l=F_l-C_l(x)\). Una máscara \(T\) de capas basta para la comparación de la marca si

\[
 \sum_{l\in T}s_l\ge \sum_l F_l-B.
\]

En efecto, el cobro de la marca es a lo sumo \(\sum_{l\in T}C_l(x)+\sum_{l\notin T}F_l\). Para obtener el menor número de capas dentro de este modelo se ordenan los ahorros de mayor a menor y se toma el prefijo más corto que alcanza el déficit. Ningún conjunto de igual tamaño puede ahorrar más, por la desigualdad entre la suma de los mayores elementos y la de cualquier subconjunto de ese tamaño. Si el déficit no es positivo se toma el conjunto vacío. La optimalidad se refiere a una sola marca y a la elección entre estos dos cobros por capa.

La minimalidad se comprueba también mediante un umbral. Si el prefijo elegido tiene tamaño \(k>0\), tomamos \(t\) igual al último ahorro elegido y verificamos

\[
 (k-1)t+\sum_l (s_l-t)_+ < \sum_l F_l - B.
\]

En efecto, cualquier máscara de tamaño a lo sumo \(k-1\) ahorra a lo sumo el miembro izquierdo, porque cada ahorro está acotado por el umbral más el exceso individual. Las columnas `threshold` y `excess` del CSV guardan el umbral y la suma de excesos. Para \(k=0\) la minimalidad es inmediata.

El archivo `Sparse24.lean` demuestra que el redondeo de una combinación de proyecciones está acotado por el cobro independiente cuando todos los valores proyectados están acotados por el máximo de la rama. Demuestra también el criterio suficiente (`sparse`) y la cota inferior por umbral (`necessary`). Los teoremas se aplican a cualquier lista de capas. La generación y comprobación de las máscaras concretas sigue siendo externa.

Al aplicar esta selección bastan **338.857 de 21.628.296 pares de marca y capa** con el cobro común. Se desglosan en 110.113 esquinas, 20.882 capas de fila, 24.689 de columna y 183.173 interiores. Para 85.200 marcas se puede usar el cobro independiente en todas las capas. Para otras 109.229 basta una capa común. Como máximo hacen falta 97. La reducción del 98,43 % se refiere a los sumandos que necesitan el cobro común. Los valores independientes se siguen necesitando, y para generar las máscaras se calcularon primero los ahorros completos de las ramas con déficit.

La generación aplica máximos sucesivos a lo largo de los ejes libres. Para comprobar los índices seleccionados se recorre de nuevo cada conjunto de candidatos y se clasifican por el conjunto exacto de coordenadas que difieren de la marca. La proyección de índice \(S\) usa el máximo de las clases cuyo conjunto de discrepancias está incluido en \(S\). Esto da una segunda comprobación de cada suma reducida con redondeo por capa. En la salida de `sparse24.py` el bit \(9u+v\) indica que para esa capa se conserva el cobro común.

## Reproducción

Se requieren Python 3.10 o posterior y un compilador C++17. Estos comandos se ejecutan desde la raíz del paquete.

~~~sh
lean Lean/Sparse24.lean
python3 exact/common24.py Lean --csv common24.csv
python3 exact/sparse24.py Lean --csv sparse24.csv
~~~

Con NumPy instalado se puede añadir `--npz common24.npz` al primer comando. Los vectores `g`, `r`, `p` contienen el grupo, el índice del perfil en el orden de PriceData21 (0 a 38) y el vértice. La tabla `parts` de forma (2808, 280, 4) contiene las sumas de esquina, filas, columnas e interior en ese orden. El CSV de la primera ejecución contiene el tamaño de un prefijo suficiente en el orden creciente de \(3^u5^v\), independiente de los ahorros. Ese criterio más sencillo necesita 384.342 pares.
